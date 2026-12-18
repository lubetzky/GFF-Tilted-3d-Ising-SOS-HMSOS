-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedJointMajorant
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceWickLinearity

/-! # Exchange a marked sum at one complete Wick occurrence -/

public section

namespace TiltedIsing.Impl.RG

/-- The joint complete majorant pays all internal positions in a marked
slot exchange, for each permutation of the external slots.
The same estimate works in the scalar sector. -/
theorem sourceRGRawColorContraction_update_tsum_of_completeMajorant
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (root : Fin r)
    (K : Fin r → SourceRGRawKernel) {I : Type*} (U : I → SourceRGRawKernel)
    (R : ℝ)
    (hGram : ∀ z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ),
      let C := jetKernelOneStepCovariance g.value z
      ‖renormalizedVertexCumulant d.family C‖ ≤ jetKernelOneStepWickMajorant d.family C R)
    (hMass : Summable (fun v : I × (Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) =>
      jetKernelOneStepCompleteMajorant d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (Function.update K root (U v.1)))
        R (fun _ _ => 1) v.2))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    sourceRGRawColorContraction g r d
      (Function.update K root (fun n a y => ∑' i, U i n a y)) d.external α x =
      ∑' i, sourceRGRawColorContraction g r d (Function.update K root (U i)) d.external α x := by
  apply sourceRGRawColorContraction_update_tsum_of_signedMass
  dsimp only
  intro π
  let X := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let Y := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
  let J (v : X × I) : I × Y :=
    (v.2, jetKernelOneStepOccurrences v.1 (α ∘ π) (x ∘ π))
  have hJ : Function.Injective J := by
    intro v w h
    refine Prod.ext (funext fun j => ?_) (congrArg Prod.fst h)
    have ht := congrFun (congrArg Prod.snd h) (Fin.castAdd d.external j)
    simpa only [J, jetKernelOneStepOccurrences, Fin.append_left] using ht
  refine (hMass.comp_injective hJ).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro v
  let F := sourceRGRawMaskedInput d.family d.mask (Function.update K root (U v.2))
  let B := jetKernelOneStepInputProduct d.family F
    (jetKernelOneStepOccurrences v.1 (α ∘ π) (x ∘ π))
  let C := jetKernelOneStepCovariance g.value v.1
  change ‖B * renormalizedVertexCumulant d.family C‖ ≤
    jetKernelOneStepCompleteMajorant (q := d.pairs) (n := d.external)
      d.family g.value F R (fun _ _ => 1) (jetKernelOneStepOccurrences v.1 (α ∘ π) (x ∘ π))
  unfold jetKernelOneStepCompleteMajorant
  simp only [one_mul, jetKernelOneStepOccurrences, Fin.append_left, norm_mul]
  exact mul_le_mul_of_nonneg_left (hGram v.1) (norm_nonneg B)

end TiltedIsing.Impl.RG
