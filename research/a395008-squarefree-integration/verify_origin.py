"""Verify that all declarations from the cited proof through threeSquaresNat are byte-identical."""
from pathlib import Path
from hashlib import sha1
root = Path(__file__).resolve().parent
source = (root / 'upstream-oeis-a275675.R1.H1.lean').read_bytes()
blob = sha1(b'blob ' + str(len(source)).encode() + b'\0' + source).hexdigest()
assert blob == '49676a8063b2dd55a262fb46209b27dfdf6cfff4'
body = source.split(b'\n', 1)[1].split(b'\ntheorem OMA.solution')[0]
split = b'\nopen Matrix\nnamespace Ankeny\n'
arithmetic, geometry = body.split(split)
assert (root / 'PublishedArithmetic.lean').read_bytes().endswith(arithmetic + b'\n')
assert (root / 'PublishedThreeSquares.lean').read_bytes().endswith(split + geometry + b'\n')
for file, part in [('PublishedArithmetic.lean', arithmetic+b'\n'), ('PublishedThreeSquares.lean', split+geometry+b'\n')]:
    prelude=(root/file).read_bytes()[:-len(part)]
    assert all(line.startswith(b'import ') for line in prelude.splitlines())
print('Verified entire published declaration text through threeSquaresNat, git blob', blob)
