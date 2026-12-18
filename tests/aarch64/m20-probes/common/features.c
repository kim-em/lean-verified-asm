/*
 * Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
 * Released under the Apache License 2.0; see LICENSE.
 */
/* Milestone 20, step 20.0: print the guest's CPU features (see hwcap.h). */
#include "hwcap.h"

int main(void) {
  m20_print_features(stdout);
  return 0;
}
