#!/usr/bin/env bash
# Given the private source packet, reconstruct the two exact integer
# determinants from scratch. CPU is sufficient. No old outputs are reused.
set -euo pipefail
umask 077
src=$(cd "$(dirname "$0")" && pwd)
lib=$(cd "$src/../cuda-probes" && pwd)
py=$(command -v "${PYTHON:-python3}")
export OMP_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$lib"
test "$#" = 1
mkdir -m 700 -- "$1"
cd "$1"
top=$PWD
mkdir mirror01 syl02 syl04 independent
cp "$src"/{derive,derive11,eleven,norms2,more,compare48,auditfaces}.py "$src/mirror-eleven.txt" "$lib"/{sites.py,rows.json} mirror01/
cd mirror01
"$py" -B -c 'import flint,sympy;print(flint.__version__,sympy.__version__)'
"$py" -B sites.py
cmp sites.json "$lib/sites.json"
"$py" -B "$lib/make_rows.py" >low.json
cmp low.json rows.json
"$py" -B eleven.py
"$py" -B derive.py
"$py" -B compare48.py
"$py" -B norms2.py J9 J10
"$py" -B more.py linear rigid critical
"$py" -B derive11.py
"$py" -B auditfaces.py
cd "$top"
project(){
   local out=$1
   local g=$2
   cd "$top/$out"
   cp "$src"/{Project.cu,full.py,project.py,fullcpu.py,crt.py} .
   cp ../mirror01/rot-{J9-0,"$g"}.json .
   if [ -n "${GPU_LOCK:-}" ]; then
       "$GPU_LOCK" "$py" -B full.py rot-J9-0.json "rot-$g.json"
   else
       "$py" -B fullcpu.py rot-J9-0.json "rot-$g.json"
   fi
   "$py" -B crt.py
   cd "$top"
}
project syl02 J10-1
project syl04 J11-0
cd independent
cp "$src"/{cpucheck.py,cert.cpp} .
g++ -O3 -march=native -std=c++20 -fPIC -shared -Wall -fopenmp cert.cpp -o cert.so
"$py" -B cpucheck.py ../syl02 ../syl04
cd ../syl04
cp "$src"/{gg,isolate,factoru,auditlast}.py .
"$py" -B gg.py ../syl02/primitive.hex primitive.hex
"$py" -B factoru.py
"$py" -B isolate.py
"$py" -B auditlast.py
cd "$top"
sha256sum -c "$src/targets.sha256"
echo 'PASS exact elimination and independent determinant checks'
