# What the elimination tests checked

[Open question and formal results](README.md) · [Zero-shear derivation](Eleven.md) · [Half-shear derivation](MirrorSign.md)

**Computational evidence.** The goal is to exclude all positive, asymmetric physical instances. That implication remains unproved. The following checks concern the coefficients and the eliminations specified in the drafts.

## Reproduce the zero-shear calculation

The [34-input list](review/elimination-probes/SHA256) includes [the volume recurrence](review/elimination-probes/eleven.py), [GPU kernel](review/elimination-probes/Project.cu), [CPU version](review/elimination-probes/fullcpu.py), [integer reconstruction](review/elimination-probes/crt.py), [second determinant implementation](review/elimination-probes/cert.cpp), [residual tests](review/elimination-probes/auditlast.py) and [33 expected output hashes](review/elimination-probes/targets.sha256). Large transform arrays are regenerated.

Use Linux, Bash, GNU coreutils, an OpenMP-enabled g++ with C++20, Python 3.12, python-flint 0.9.0 and SymPy 1.14.0. Keep Python assertions enabled. From this directory choose a new path on writable storage. A CPU suffices.

```bash
set -eu
export RESULTS="$PWD/reconstruction"
(
  cd review
  sha256sum -c elimination-probes/SHA256
  unset GPU_LOCK
  PYTHON=python3 bash elimination-probes/rebuild.sh "$RESULTS"
  sha256sum -c elimination-probes/SHA256
)
python3 -B independent/mirror_normalize.py
python3 -B independent/mirror_coprime.py 65537
python3 -B independent/mirror_coprime.py 1000039
```

The independent scripts take the result path from `RESULTS`. The GPU alternative uses the same driver with `GPU_LOCK` set to the path of an executable that runs its arguments unchanged with exclusive access to the device. For a dedicated, otherwise idle GPU this can be a two-line shell script with a shebang and `exec "$@"`. Set `NVRTC_SO` to the path of libnvrtc and make its dependencies available. The [driver](review/cuda-probes/gpuwork.py) targets CUDA architecture `sm_89`. The CPU comparison has no CUDA runtime requirement.

## Recorded comparisons

The final CPU reconstruction took 673.37 seconds. All 33 generated hashes matched. An earlier launcher omitted a degree field needed by the reconstruction reader and did not complete. The two full prime grids retained two extra check primes each. All entries matched a separately coded CPU elimination. The changed-grid controls exposed 49,152 and 98,304 errors respectively.

| Quantity | Size 47 | Size 58 |
| --- | ---: | ---: |
| Primes × samples | 862 × 16,384 | 1,240 × 32,768 |
| Evaluations | 14,123,008 | 40,632,320 |
| Coefficient bound in bits | 25,701 | 36,717 |
| Reconstruction modulus in bits | 25,709 | 36,727 |
| Context + CUDA compilation, s | 0.177 | 0.186 |
| Upload + download, s | 0.019 | 0.040 |
| GPU calculation, s | 0.064 | 0.429 |
| Whole GPU array driver, s | 4.75 | 12.50 |
| Independent CPU calculation, s | 10.31 | 40.25 |

The driver time includes preparation and output. The CPU implementation uses a different elimination. These timings cannot be read as a speed ratio for the entire proof.

The [particle calculation](independent/mirror_eleven.py) supplied [48 exact examples](review/elimination-probes/mirror-eleven.txt). The normalization test compared 1,008 coefficients under 144 signed clocks and rejected all 288 altered pitch or clock choices. The [independent resultant](independent/mirror_coprime.py) treated degrees 14 and 15 over the rationals before reducing. Both primes in the instructions passed the four residual tests. The extra equations matter. A factor removed from a polynomial in the interior still requires a separate boundary argument.

## Half shear

The [sign tests](review/mirror-site-probes/positive.py) split the positive range at rational boundaries. The [independent particle calculation](independent/mirror_half.py) reconstructed 120 central mass lists including 90 positive ones and checked 480 predictions, including 48 at the split $3/7$. All 120 altered shears were detected. A [second direct calculation](review/mirror-site-probes/direct.py) exercised 576 cases, with 106 positive diagrams and 288 altered tests. Run these with Python assertions enabled and python-flint 0.9.0. Their role is to test the proposed identities and their signs. They leave the [proof obligations](README.md#half-shear) open.
