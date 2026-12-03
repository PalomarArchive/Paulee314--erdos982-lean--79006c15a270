#!/bin/bash
# Build the Palomar package: Challenge (with its deliberate sorry), the proof library, Solution, AxiomAudit.
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if [ ! -d .lake/packages/mathlib ]; then
  mkdir -p .lake && cp -c -R ../erdos699_lean/.lake/packages .lake/   # APFS clone of the already-downloaded Mathlib
fi
( time lake build ) > build.log 2>&1
echo "EXIT=$?" >> build.log
