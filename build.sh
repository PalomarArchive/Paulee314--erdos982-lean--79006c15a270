#!/bin/bash
# Build Challenge (with its deliberate sorry), the proof library, Solution and AxiomAudit.
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
( time lake build ) > build.log 2>&1
echo "EXIT=$?" >> build.log
