#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
lake build +Liouville Liouville.TowerLiterature
lake env lean AuditFast.lean
lake env lean AuditLiterature.lean
