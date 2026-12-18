-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellRunningReserve
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellQuotientSourceWeight
import Mathlib.Tactic

/-! # Periodized running source words in the shell norm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The physical projection of a complete field word keeps its degree
and labels, and projects every field coordinate to the quotient. -/
@[expose] def hmsosSampledShell_projectRunningWord
    (Γ : AddSubgroup (ℤ × ℤ))
    (z : Σ n : {n : ℕ // 2 ≤ n}, Fin n.val → JetLeg × (ℤ × ℤ)) :
    Σ n : {n : ℕ // 2 ≤ n}, Fin n.val → JetLeg × ((ℤ × ℤ) ⧸ Γ) :=
  ⟨z.1, fun i => ((z.2 i).1, (z.2 i).2)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The sum in the mixed-child norm commutes with projection of all the
fields. Unit leg phases are kept inside the signed fibre sum. This
works for the evaluated source row with an empty list of marks, and
for a fixed Taylor tuple with every source position included in the
diameter (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_runningPeriodization_mass_le
    (Γ : AddSubgroup (ℤ × ℤ)) {m : ℕ} (src : Fin m → ℤ × ℤ)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let X := Σ n : {n : ℕ // 2 ≤ n}, Fin n.val → JetLeg × (ℤ × ℤ)
    let Y := Σ n : {n : ℕ // 2 ≤ n}, Fin n.val → JetLeg × ((ℤ × ℤ) ⧸ Γ)
    let project : X → Y := hmsosSampledShell_projectRunningWord Γ
    let W (z : X) := jetPositionWeight κ s (Fin.append src (fun i => (z.2 i).2))
    let Q (q : Y) := finiteVolumeJetBBFPositionWeight Γ κ s
      (Fin.append (fun i => (src i : (ℤ × ℤ) ⧸ Γ)) (fun i => (q.2 i).2))
    ∀ (K χ : X → ℂ), (∀ z, ‖χ z‖ = 1) →
      Summable (fun z => W z * ‖K z‖) →
      let P (q : Y) := ∑' z : project ⁻¹' {q}, χ z.val * K z.val
      (∀ q : Y, Summable (fun z : project ⁻¹' {q} => ‖χ z.val * K z.val‖)) ∧
      Summable (fun q => Q q * ‖P q‖) ∧
      (∑' q, Q q * ‖P q‖) ≤ ∑' z, W z * ‖K z‖ := by
  intro X Y project W Q K χ hχ hK P
  let mass (z : X) := W z * ‖K z‖
  have hW (z : X) : 1 ≤ W z :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hQ (q : Y) : 0 ≤ Q q := Real.exp_nonneg _
  have hWQ (z : X) : Q (project z) ≤ W z := by
    let fields := fun i => (z.2 i).2
    have h := hmsosSampledShell_quotientWeight_le_lift Γ (Fin.append src fields) hκ hs
    have he : (fun i => ((Fin.append src fields i : ℤ × ℤ) : (ℤ × ℤ) ⧸ Γ)) =
        Fin.append (fun i => (src i : (ℤ × ℤ) ⧸ Γ)) (fun i => (fields i : (ℤ × ℤ) ⧸ Γ)) := by
      funext i
      exact Fin.addCases (fun j => by simp) (fun j => by simp) i
    rw [he] at h
    exact h
  let F (q : Y) := project ⁻¹' ({q} : Set Y)
  let S (q : Y) := ∑' z : F q, mass z.val
  have hLift (q : Y) : Summable (fun z : F q => mass z.val) :=
    hK.comp_injective Subtype.val_injective
  have hplain (q : Y) : Summable (fun z : F q => ‖χ z.val * K z.val‖) := by
    refine (hLift q).of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    rw [norm_mul, hχ, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (hW z.val)
  have hle (q : Y) : Q q * ‖P q‖ ≤ S q := by
    calc
      _ ≤ Q q * (∑' z : F q, ‖χ z.val * K z.val‖) :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hplain q)) (hQ q)
      _ ≤ _ := by
        rw [← tsum_mul_left]
        apply ((hplain q).mul_left (Q q)).tsum_le_tsum _ (hLift q)
        intro z
        rw [norm_mul, hχ, one_mul]
        have he : project z.val = q := z.property
        have h := hWQ z.val
        rw [he] at h
        exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  have hOuter : Summable (fun q => S q) := by
    let e := Equiv.sigmaFiberEquiv project
    have hF : Summable (fun a : (Σ q, F q) => mass a.2.val) := e.summable_iff.mpr hK
    exact ((summable_sigma_of_nonneg (fun a : (Σ q, F q) =>
      mul_nonneg (zero_le_one.trans (hW a.2.val)) (norm_nonneg _))).mp hF).2
  have hMass : Summable (fun q => Q q * ‖P q‖) :=
    hOuter.of_nonneg_of_le (fun q => mul_nonneg (hQ q) (norm_nonneg _)) hle
  exact ⟨hplain, hMass, (hMass.tsum_le_tsum hle hOuter).trans_eq (hK.hasSum.tsum_fiberwise project).tsum_eq⟩

end TiltedIsing.Impl.Transfer

end
