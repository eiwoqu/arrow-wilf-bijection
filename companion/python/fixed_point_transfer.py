"""Linear-time fixed-point transfer from the accompanying manuscript.

Public pure functions accept an iterable containing each integer 1,...,n once
and return tuples. The empty permutation is permitted. Fixed points always
refer to the max-first Foata inverse, not to positions of the one-line word.
Inputs are assumed valid; the small command-line demonstration validates them.

Example: python3 fixed_point_transfer.py 3 5 1 2 6 4
Inverse: python3 fixed_point_transfer.py --inverse 4 5 6 2 3 1
Importing this module performs no enumeration or file writes.
"""


def foata_fixed_points(word):
    """Return the Foata-inverse singleton values in increasing order, O(n)."""
    word = tuple(word)
    result = []
    record = 0
    size = len(word)
    for index, value in enumerate(word):
        if value > record:
            record = value
            if index + 1 == size or word[index + 1] > value:
                result.append(value)
    return tuple(result)


def forward(word):
    """Apply the manuscript's transfer bijection in O(n) time and space."""
    word = tuple(word)
    fixed = foata_fixed_points(word)
    if not fixed:
        return word
    size = len(word)
    greatest = fixed[-1]
    pivot = size + 1 - greatest
    reduced = tuple(value for value in word if value != greatest)

    # Find the first marker and the last record of the ordinary prefix.
    first_marker = len(reduced)
    prefix_record = 0
    last_record_index = -1
    for index, value in enumerate(reduced):
        if value < greatest:
            first_marker = index
            break
        if value > prefix_record:
            prefix_record = value
            last_record_index = index

    # A prefix singleton can only be its final letter, because the full
    # reduced word has no ordinary singleton. Move it past its old cycle tail.
    if first_marker > 0 and last_record_index == first_marker - 1:
        moved = reduced[first_marker - 1]
        end = first_marker
        while end < len(reduced) and reduced[end] < moved:
            end += 1
        reduced = (reduced[:first_marker - 1] + reduced[first_marker:end]
                   + (moved,) + reduced[end:])
        first_marker -= 1

    result = []
    for index, value in enumerate(reduced):
        if index == first_marker:
            result.append(pivot)
        result.append(pivot + value if value < greatest else value - greatest)
    if first_marker == len(reduced):
        result.append(pivot)
    return tuple(result)


def inverse(word):
    """Invert the manuscript's transfer bijection in O(n) time and space."""
    word = tuple(word)
    fixed = foata_fixed_points(word)
    if not fixed:
        return word
    size = len(word)
    pivot = fixed[0]
    greatest = size + 1 - pivot
    reduced = tuple(greatest + value if value < pivot else value - pivot
                    for value in word if value != pivot)

    # One scan finds both the first marker and the greatest ordinary singleton.
    first_marker = len(reduced)
    last_singleton_index = -1
    record = 0
    reduced_size = len(reduced)
    for index, value in enumerate(reduced):
        if value < greatest and first_marker == reduced_size:
            first_marker = index
        if value > record:
            record = value
            if value > greatest and (index + 1 == reduced_size
                                     or reduced[index + 1] > value):
                last_singleton_index = index
    if last_singleton_index >= 0:
        moved = reduced[last_singleton_index]
        reduced = (reduced[:first_marker] + (moved,)
                   + reduced[first_marker:last_singleton_index]
                   + reduced[last_singleton_index + 1:])

    # First value above greatest is the next cycle maximum. Inserting here
    # merges the new singleton into already ordered cycles without sorting.
    result = []
    inserted = False
    for value in reduced:
        if not inserted and value > greatest:
            result.append(greatest)
            inserted = True
        result.append(value)
    if not inserted:
        result.append(greatest)
    return tuple(result)


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inverse", action="store_true", help="use inverse map")
    parser.add_argument("labels", nargs="*", type=int,
                        help="permutation labels separated by spaces; default: 3 5 1 2 6 4")
    args = parser.parse_args()
    source = tuple(args.labels) if args.labels else (3, 5, 1, 2, 6, 4)
    seen = [False] * (len(source) + 1)
    for label in source:
        if label < 1 or label > len(source) or seen[label]:
            parser.error("labels must contain each integer 1,...,n exactly once")
        seen[label] = True
    output = inverse(source) if args.inverse else forward(source)
    recovered = forward(output) if args.inverse else inverse(output)
    print(json.dumps({"direction": "inverse" if args.inverse else "forward",
                      "input": source, "input_foata_fixed_points": foata_fixed_points(source),
                      "output": output, "output_foata_fixed_points": foata_fixed_points(output),
                      "recovered": recovered, "round_trip_passed": recovered == source},
                     indent=2))
