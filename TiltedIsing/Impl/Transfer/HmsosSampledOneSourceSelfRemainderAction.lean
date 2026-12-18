-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfOperator
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfCoordinate
import Mathlib.Tactic

/-! # Exact action of the single-child remainder block -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The single-child remainder map acts on the weighted coefficients of
the normalized self-contraction of the running representative. It sees
no quadratic contact at positive output degree (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceSelfRemainderOperator_apply_of_weightedCoordinates
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
    (hκ : 0 < κ) (hρ : 0 < ρ) (ζ : ℂ)
    (hreserve : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (W : SourceRGRawKernel) (v : SourceRGRawSourceSpace)
    (hv : ∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
      W (2 * i.1 + 2) i.2.1 i.2.2)
    (result : SourceRGRawSourceSpace)
    (hresult : ∀ k, HasSum (fun i => v i * sourceRGRawSelfRemainderColumn g ζ κ ρ s i k) (result k))
    (k : SourceRGRawSourceIndex) :
    result k = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) k : ℂ) *
      sourceRGRawNormalize ζ (fun n α x => ∑' z : JetKernelOneStepCanonicalSelfIndex,
        sourceRGRawColorContraction g 1 z.datum (fun _ => W) n α x)
        (2 * k.1 + 2) k.2.1 k.2.2 := by
  obtain ⟨C, -, hmass⟩ := sourceRGRawSelfRemainderColumn_mass_of_shellReserve hκ
  let I := SourceRGRawSourceIndex
  let Z := JetKernelOneStepCanonicalSelfIndex
  let n := 2 * k.1 + 2
  let A := (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) k : ℂ) * ζ⁻¹ ^ (n / 2)
  let H (U : SourceRGRawKernel) (z : Z) :=
    sourceRGRawColorContraction g 1 z.datum (fun _ => U) n k.2.1 k.2.2
  let Q (i : I) (z : Z) := A * H (sourceRGRawWeightedCoordinateKernel κ ρ s i) z
  let F (u : I × Z) := v u.1 * Q u.1 u.2
  let B := 2 * C * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
  have hQ (i : I) : Summable (fun z => ‖Q i z‖) ∧ (∑' z, ‖Q i z‖) ≤ B := by
    obtain ⟨hsum, hZ, hb⟩ := hmass ζ G hρ hreserve i
    let T (z : Z) (u : SourceRGRawSourceIndex) :=
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) u : ℂ) *
        sourceRGRawNormalize ζ (sourceRGRawColorContraction g 1 z.datum
          (fun _ => sourceRGRawWeightedCoordinateKernel κ ρ s i))
          (2 * u.1 + 2) u.2.1 u.2.2
    have hle z : ‖Q i z‖ ≤ ∑' u, ‖T z u‖ := by
      rw [show Q i z = T z k by simp only [T, Q, H, A, n, sourceRGRawNormalize, mul_assoc]]
      exact (hsum z).le_tsum k (fun _ _ => norm_nonneg _)
    exact ⟨hZ.of_nonneg_of_le (fun _ => norm_nonneg _) hle, (Summable.tsum_le_tsum hle
      (hZ.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hZ).trans hb⟩
  have hvabs : Summable (fun i : I => ‖v i‖) := by simpa using v.2.summable
  have hF : Summable (fun u => ‖F u‖) := by
    apply (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
    simp only [F, norm_mul, tsum_mul_left]
    exact ⟨fun i => (hQ i).1.mul_left _, (hvabs.mul_right B).of_nonneg_of_le
      (fun _ => by positivity) (fun i => mul_le_mul_of_nonneg_left (hQ i).2 (norm_nonneg _))⟩
  have hi (i : I) : (∑' z : Z, F (i, z)) = v i * sourceRGRawSelfRemainderColumn g ζ κ ρ s i k := by
    simp only [F, Q, H, A, sourceRGRawSelfRemainderColumn, sourceRGRawNormalize, sourceRGRawSelfColumn,
      tsum_mul_left, n, mul_assoc]
    rfl
  have hz (z : Z) : (∑' i : I, F (i, z)) = A * H W z := by
    have he := hmsosSampledOneSourceColorContraction_self_eq_columns_of_weightedCoordinates
      G hs hρ V hV W v hv z (show 0 < n by dsimp [n]; omega) k.2.1 k.2.2
    change H W z = ∑' i : I, v i * H (sourceRGRawWeightedCoordinateKernel κ ρ s i) z at he
    rw [he, ← tsum_mul_left]
    exact tsum_congr fun i => by dsimp only [F, Q]; ring
  calc
    _ = ∑' i : I, ∑' z : Z, F (i, z) :=
      (hresult k).tsum_eq.symm.trans (tsum_congr fun i => (hi i).symm)
    _ = ∑' u : I × Z, F u := hF.of_norm.tsum_prod.symm
    _ = ∑' u : Z × I, F (u.2, u.1) := ((Equiv.prodComm Z I).tsum_eq F).symm
    _ = ∑' z : Z, A * H W z := hF.of_norm.prod_symm.tsum_prod.trans (tsum_congr hz)
    _ = _ := by
      rw [tsum_mul_left]
      simp only [A, H, n, sourceRGRawNormalize, mul_assoc]
      rfl

end TiltedIsing.Impl.RG
