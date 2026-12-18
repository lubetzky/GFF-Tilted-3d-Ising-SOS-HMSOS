-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledComparisonNorm

/-! # Ordinary and one-source instances of the labelled norm

The mass parameter is the source degree: `0` for ordinary coefficients and
`1` for coefficients linear in one source. The families are indexed by the
same coefficient addresses on both sides of a comparison, so subtraction is
performed before taking the weighted variation mass.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The comparison norm on the ordinary, zero-source carrier at period
`T`. The field, derivative lists, scales, and addresses are fixed by the
caller; only the member of the finite-mass carrier varies. -/
@[expose] noncomputable def ordinaryNativeSampledNorm
    {I : Type*} (f : I → ℕ) (T κ ρ s r : ℝ)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : nativeJetFiniteFamilies 0 f T κ ρ s r dirs) : ℝ :=
  nativeJetFamilyRealNorm 0 f T κ ρ s r dirs U

/-- The comparison norm on the carrier with one source slot. The extra
source coordinate receives the engineering factor `s` in `nativeJetMass`. -/
@[expose] noncomputable def oneSourceNativeSampledNorm
    {I : Type*} (f : I → ℕ) (T κ ρ s r : ℝ)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : nativeJetFiniteFamilies 1 f T κ ρ s r dirs) : ℝ :=
  nativeJetFamilyRealNorm 1 f T κ ρ s r dirs U

/-- The ordinary norm inherits the triangle inequality on aligned signed
coefficient families. -/
theorem ordinaryNativeSampledNorm_sub_le
    {I : Type*} (f : I → ℕ) (t κ ρ s r : ℝ)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U V W : nativeJetFiniteFamilies 0 f t κ ρ s r dirs) :
    ordinaryNativeSampledNorm f t κ ρ s r dirs (U - W) ≤
      ordinaryNativeSampledNorm f t κ ρ s r dirs (U - V) +
        ordinaryNativeSampledNorm f t κ ρ s r dirs (V - W) := by
  simpa only [ordinaryNativeSampledNorm] using
    nativeJetFamilyRealNorm_sub_le 0 f t κ ρ s r dirs U V W

/-- The one-source norm inherits the same triangle inequality, with its
source-coordinate weight held fixed across the subtraction. -/
theorem oneSourceNativeSampledNorm_sub_le
    {I : Type*} (f : I → ℕ) (t κ ρ s r : ℝ)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U V W : nativeJetFiniteFamilies 1 f t κ ρ s r dirs) :
    oneSourceNativeSampledNorm f t κ ρ s r dirs (U - W) ≤
      oneSourceNativeSampledNorm f t κ ρ s r dirs (U - V) +
        oneSourceNativeSampledNorm f t κ ρ s r dirs (V - W) := by
  simpa only [oneSourceNativeSampledNorm] using
    nativeJetFamilyRealNorm_sub_le 1 f t κ ρ s r dirs U V W

end TiltedIsing.Impl.Reference.Packet7R1
