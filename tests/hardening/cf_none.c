/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 *
 * A C object compiled with -fcf-protection=none: linked with the CET objects, it must clear
 * the output's IBT and SHSTK bits (GNU_PROPERTY_X86_FEATURE_1_AND is ANDed over the inputs).
 */
int cf_none_unused(int x) { return x + 1; }
