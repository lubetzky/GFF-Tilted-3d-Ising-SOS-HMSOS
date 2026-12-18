-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySampledHistoryDisc
public import TiltedIsing.Impl.RG.DensityMarkedBirthColumns
public import TiltedIsing.Impl.RG.DensityReferenceMemory
public import TiltedIsing.Impl.RG.DensityNativeIncomingWords
public import TiltedIsing.Impl.RG.DensityReferenceVolume

/-! # Density scale caps for the stopped selector -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Reference.GMT17Printed

local notation "historyCap" => packet8Density_selectedLinearHistory_of_proposition10
local notation "memoryCap" => packet8_referenceMemory_of_proposition10
local notation "columnCap" => packet8_referenceMemory_tendsto_of_proposition10
local notation "incomingCap" => packet8Density_nativeBirthIncomingWords_of_proposition10
local notation "volumeCap" => selectedNativeOneSourceComplexDisc_with_finiteDensityLimits_of_proposition10

/-- Fix the caps for the sampled history, signed memory and its finite-volume
limits, native incoming words and finite-density limits before choosing the
stopped member. -/
noncomputable def packet8AtomicDensityStoppedScaleCap
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input) : P188.Pos :=
  let H := historyCap support.val support.property hPrinted
  let M := memoryCap support.val support.property hPrinted
  let I := incomingCap support.val support.property hPrinted
  let V := volumeCap support.val support.property hPrinted
  let C := columnCap support.val support.property hPrinted
  ⟨min (min H.choose M.choose) (min I.choose (min V.choose C.choose)),
    lt_min (lt_min H.choose_spec.1 M.choose_spec.1)
      (lt_min I.choose_spec.1 (lt_min V.choose_spec.1 C.choose_spec.1))⟩

/-- The density consumers can use the same selected scale. -/
theorem packet8AtomicDensityStoppedScaleCap_spec
    {support : P188.Pos} {hPrinted : GMT17Proposition10Input} {s : ℝ}
    (hs : s ≤ (packet8AtomicDensityStoppedScaleCap support hPrinted).val) :
    s ≤ (historyCap support.val support.property hPrinted).choose ∧
    s ≤ (memoryCap support.val support.property hPrinted).choose ∧
    s ≤ (incomingCap support.val support.property hPrinted).choose ∧
    s ≤ (volumeCap support.val support.property hPrinted).choose ∧
    s ≤ (columnCap support.val support.property hPrinted).choose :=
  ⟨hs.trans ((min_le_left ..).trans (min_le_left ..)),
    hs.trans ((min_le_left ..).trans (min_le_right ..)),
    hs.trans ((min_le_right ..).trans (min_le_left ..)),
    hs.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))),
    hs.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))⟩

end TiltedIsing.Impl.RG.Weak51
