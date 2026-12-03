#!/bin/bash
# usage: compile.sh Module ...   (one lean job at a time)
cd /opt/mathlib
export PATH=/opt/lean435/bin:$PATH
LP=$(lake env printenv LEAN_PATH):/home/claude/s5/certfiles/local
for m in "$@"; do
  f=/home/claude/s5/certfiles/local/LongTable/$m.lean
  s=$(date +%s.%N)
  LEAN_PATH=$LP lean --root=/home/claude/s5/certfiles/local -o ${f%.lean}.olean $f > /home/claude/s5/certfiles/local/log_$m.txt 2>&1
  rc=$?
  e=$(date +%s.%N)
  echo "$m rc=$rc secs=$(echo "$e - $s" | bc)" | tee -a /home/claude/s5/certfiles/compile_results.txt
done
