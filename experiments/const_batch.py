"""Reproduce the arbitrary-seed experiments using the compiled scanner.

Run from the repository root. Each scanner call has an 18 minute timeout.
The suite argument selects independent sets of trials. Output is streamed in
run blocks to the requested experiments/const_*.csv file.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess


def trial(binary, spec):
    name, m, n, seed, points = spec
    cmd = [binary, str(m), str(n), str(seed)]
    if points is not None:
        cmd.append("stdin")
    result = subprocess.run(
        cmd, text=True, input=points, stdout=subprocess.PIPE, check=True, timeout=1080
    )
    return f"run,{name},{m},{n},{seed}\n{result.stdout}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("suite", choices=["all", "replicates", "long", "structured"])
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()

    if args.suite == "all":
        specs = [(f"uniform-{m}", m, 131072, 1000 + m, None) for m in range(2, 21)]
    elif args.suite == "replicates":
        specs = [
            (f"uniform-{m}-{r}", m, 100000, 2000 + 100 * m + r, None)
            for m in (2, 5, 10, 15, 20)
            for r in (1, 2)
        ]
    elif args.suite == "long":
        specs = [
            ("uniform-long-2", 2, 524288, 1002, None),
            ("uniform-long-10", 10, 524288, 1010, None),
            ("uniform-long-20", 20, 262144, 1020, None),
        ]
    else:
        specs = [
            ("one-at-zero", 1, 16384, 0, "0"),
            ("dyadic-prefix", 4, 131072, 0, "0 0.25 0.5 0.75"),
            ("distinct-near-antipodal", 2, 131072, 0, "0 0.50000095367431640625"),
            ("clustered", 20, 131072, 0, " ".join(str(i / 4096) for i in range(20))),
            ("one-random-position", 1, 16384, 1001, None),
        ]
    with ThreadPoolExecutor(args.jobs) as pool, args.output.open("w") as out:
        for result in pool.map(lambda spec: trial(args.binary, spec), specs):
            out.write(result)
            out.flush()
            print(result.splitlines()[0], flush=True)


if __name__ == "__main__":
    main()
