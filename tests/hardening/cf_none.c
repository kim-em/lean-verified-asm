/*
 * Copyright (c) 2026 the lean-x86-64-asm contributors. All rights reserved.
 * Released under the MIT licence, see the LICENSE file.
 *
 * A C object compiled with -fcf-protection=none: linked with the CET objects, it must clear
 * the output's IBT and SHSTK bits (GNU_PROPERTY_X86_FEATURE_1_AND is ANDed over the inputs).
 */
int cf_none_unused(int x) { return x + 1; }
