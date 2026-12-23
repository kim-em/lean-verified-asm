/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * A C object compiled with -mbranch-protection=none, so with no property note: linked with the
 * marked objects (tests/aarch64/hardening/run.sh, claim 2), it must leave the output with no
 * note and no PT_GNU_PROPERTY (GNU_PROPERTY_AARCH64_FEATURE_1_AND is ANDed over the inputs).
 */
int cf_none_unused(int x) { return x + 1; }
