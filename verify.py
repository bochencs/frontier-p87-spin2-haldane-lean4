from hashlib import sha256
from itertools import product
from math import comb, prod
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
SPINS = range(5)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_sources():
    manifest = ROOT / 'SHA256SUMS'
    if manifest.exists():
        for line in manifest.read_text().splitlines():
            digest, name = line.split('  ', 1)
            require(sha256((ROOT / name).read_bytes()).hexdigest() == digest, name)
    project = ROOT / 'lean'
    require((project / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0',
            'unexpected toolchain')
    log = (ROOT / 'proof_verification_output.txt').read_text()
    require(log.startswith('Lean (version 4.35.0,'), 'replay toolchain')
    require('Build completed successfully' in log and 'error:' not in log, 'build')
    forbidden = re.compile(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|'
                           r'ofReduceBool|ofReduceNat|sorryAx|extern|run_tac)\b')
    files = [project / 'P87.lean', *sorted((project / 'P87').glob('*.lean'))]
    modules = set()
    for source in files:
        text = source.read_text()
        require(not forbidden.search(text), source.name)
        modules.add('.'.join(source.relative_to(project).with_suffix('').parts))
    require(modules == set(re.findall(r'^replaying (\S+)$', log, re.M)), 'module replay')
    for num in range(17):
        source = (project / 'P87' / f'Block{num}.lean').read_text()
        require(f'P87.runBlock {num} = true := by decide +kernel' in source, f'block {num}')
    for name in ('casimir_projector', 'ground_exists', 'spectral_gap', 'H_squared',
                 'constant_excitation', 'chain_gap', 'endpoint_of_four', 'all_blocks',
                 'four_site', 'projector_gap', 'frontier_projector'):
        require(f"'P87.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                in log, name)
    require('theorem frontier_projector : UniformGap 0 (3 / 16)' in files[0].read_text(),
            'endpoint')


def check_casimir():
    pairs = list(product(SPINS, repeat=2))
    row_sums = dict.fromkeys(pairs, 0)
    for source in pairs:
        column = {pair: int(pair == source) for pair in pairs}
        for shift in (0, 2, 6, 12):
            column = {(left, right):
                      (12 + 2 * (2 - left) * (2 - right) - shift) * column[left, right]
                      + (4 - left) * right * column.get((left + 1, right - 1), 0)
                      + left * (4 - right) * column.get((left - 1, right + 1), 0)
                      for left, right in pairs}
        for pair, value in column.items():
            target = 40320 * prod(comb(4, idx) for idx in source) if sum(pair) == sum(source) else 0
            require(value * comb(8, sum(pair)) == target, 'Casimir polynomial')
            row_sums[pair] += value
    require(all(total == 40320 for total in row_sums.values()), 'constant bond eigenstate')


def sector(num):
    states = [row for row in product(SPINS, repeat=4) if sum(row) == num]
    index = {row: pos for pos, row in enumerate(states)}
    size = len(states)
    total = [[0] * size for _ in states]
    loss = [[0] * size for _ in states]
    for pos, row in enumerate(states):
        for site, coefficient in enumerate((175, 35, 175)):
            charge = sum(row[site:site + 2])
            for left in SPINS:
                right = charge - left
                if right not in SPINS:
                    continue
                col = index[row[:site] + (left, right) + row[site + 2:]]
                rate, rem = divmod(280 * comb(4, left) * comb(4, right), comb(8, charge))
                require(rem == 0, 'projector denominator')
                total[pos][col] += rate
                loss[pos][col] += coefficient * rate
        require(sum(total[pos]) == 840, 'row sum')
    columns = list(zip(*total))
    result = []
    for pos, row in enumerate(states):
        weight = prod(comb(4, idx) for idx in row)
        result.append([weight * (sum(first * second for first, second in zip(total[pos], col))
                                 - loss[pos][idx]) for idx, col in enumerate(columns)])
    return result


def positive_rank(matrix):
    require(matrix == list(map(list, zip(*matrix))), 'symmetry')
    previous = 1
    rank = 0
    while matrix:
        head = matrix[0]
        pivot = head[0]
        require(pivot >= 0, 'negative pivot')
        if not pivot:
            require(not any(head), 'nonzero null row')
            matrix = [row[1:] for row in matrix[1:]]
            continue
        reduced = []
        for row in matrix[1:]:
            values = []
            for idx in range(1, len(row)):
                value, rem = divmod(pivot * row[idx] - row[0] * head[idx], previous)
                require(rem == 0, 'inexact elimination')
                values.append(value)
            reduced.append(values)
        matrix = reduced
        previous = pivot
        rank += 1
    return rank


def main():
    check_sources()
    check_casimir()
    ranks = [positive_rank(sector(num)) for num in range(17)]
    first = [1, 4, 10, 19, 31, 42, 50, 55]
    require(ranks == first + [57] + first[::-1], 'sector ranks')
    diagonal = [(280 - loss) // 35 for loss in (175, 35, 175)]
    require(diagonal == [3, 7, 3] and 16 - sum(diagonal) == 3, 'transfer')
    print('Verified source hygiene, replay coverage, 625 Casimir entries and 17 sectors.')
    print(f'Positive rank: {sum(ranks)}. Projector gap lower bound: 3/16.')


if __name__ == '__main__':
    main()
