-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingUnmarkedLabels
public import TiltedIsing.Impl.RG.ReferenceUVTraceProductLabelSplit
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # Coupling, trace and product with arbitrary unmarked source slots -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Splitting the marked coupling label leaves the two-marked trace
and all ordered divisions of the unmarked labels between the two
single-marked source cumulants. Each original source label is assigned
exactly once, with its own test. -/
theorem referenceUV_torusIntegratedBareCumulant_traceProduct
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let T := ReferenceUVSquareTorus L
    let A := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let base := referenceUV_torusIntegratedBareWord (r := r) L hL M v χ φ
    let I := Fin ((r+q)+3)
    let b : Fin (r+q) ↪ I := Fin.castAddEmb 3
    let S : Finset I := Finset.univ.map b
    let g : I := Fin.natAdd (r+q) (0 : Fin 3)
    let p : I := Fin.natAdd (r+q) (1 : Fin 3)
    let m : I := Fin.natAdd (r+q) (2 : Fin 3)
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    let Y : I → Algebra A :=
      Fin.addCases (motive := fun _ => Algebra A) base (fun _ : Fin 3 => V)
    let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P
    gaussianCovarianceJointCumulant C (fun i : Fin ((r+1)+q) => referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL M v χ φ i)) =
      (∫ z : T × T, v (z.1-z.2) • referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n v χ φ P z) +
      ∑ U ∈ S.powerset, ∫ z : T × T, v (z.1-z.2) • (K (insert p U) z * K (insert m (S \ U)) z) := by
  classical
  intro T A C base I b S g p m V Y K
  let ρ := referenceUV_densityOnTorus L hL M
  let W (i : I) (z : T × T) := if i = g then ρ true z.1 * ρ false z.2 else
    if i = p then ρ true z.1 else if i = m then ρ false z.2 else Y i
  let K' (U : Finset I) (z : T × T) := gaussianCovarianceJointCumulant C
    (fun i : U => referenceUV_externalSubstitution P (W i z))
  let E : Fin (r+q) ≃ S := Equiv.ofBijective
    (fun i => ⟨b i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h => b.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  have hs {i : I} (hi : i ∈ S) : i.val < r+q := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact a.isLt
  have hg : g ∉ S := fun h => (Nat.lt_irrefl (r+q)) (hs h)
  have hp : p ∉ S := by intro h; have H := hs h; change r+q+1 < r+q at H; omega
  have hm : m ∉ S := by intro h; have H := hs h; change r+q+2 < r+q at H; omega
  have hgp : g ≠ p := by intro h; have H := congrArg Fin.val h; change r+q+0 = r+q+1 at H; omega
  have hgm : g ≠ m := by intro h; have H := congrArg Fin.val h; change r+q+0 = r+q+2 at H; omega
  have hpm : p ≠ m := by intro h; have H := congrArg Fin.val h; change r+q+1 = r+q+2 at H; omega
  have hV : GrassmannEven V :=
    (referenceDensityTorusInteraction_even_zeroScalar L hL M 1 (referenceUV_potentialFourier L v)).1
  have hY (i : I) : GrassmannEven (Y i) := by
    refine Fin.addCases (m := r+q) (n := 3) (motive := fun i => GrassmannEven (Y i)) ?_ ?_ i
    · intro k
      simp only [Y, Fin.addCases_left]
      exact referenceUV_torusIntegratedBareWord_even L hL M v hv hev χ φ hφ k
    · intro k
      simpa only [Y, Fin.addCases_right] using hV
  let X (i : I) := referenceUV_externalSubstitution P (Y i)
  have hCom (i j : I) : Commute (X i) (X j) := ((hY i).commute _).map _
  have hFormal := referenceUV_torusCumulant_insertInteraction_traceProduct
    L h (h+(n : ℤ)) M P Y hY g p m hgp hgm hpm S hg hp hm v hv
  change gaussianCovarianceJointCumulant C
      (fun i : ↥(insert g S) => referenceUV_externalSubstitution P
        (if i.val = g then V else Y i)) =
      (∫ z : T × T, v (z.1-z.2) • K' (insert m (insert p S)) z) +
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
        ∫ z : T × T, v (z.1-z.2) • (K' (insert p a.1.support) z * K' (insert m a.2.support) z) at hFormal
  have hArg : (fun i : ↥(insert g S) => referenceUV_externalSubstitution P
        (if i.val = g then V else Y i)) = fun i : ↥(insert g S) => X i := by
    funext i
    by_cases hi : i.val = g
    · have hh : Y g = V := by simp only [Y, g, Fin.addCases_right]
      simp only [X, hi, hh, ite_true]
    · simp only [ite_eq_right hi, X]
  rw [hArg] at hFormal
  have hReindex := referenceUV_gaussianCovarianceJointCumulant_insert_last C S g hg E X hCom
  have hbase : (fun i : Fin (r+q) => X (E i)) = fun i => referenceUV_externalSubstitution P (base i) := by
    funext i
    change referenceUV_externalSubstitution P (Fin.addCases (motive := fun _ => Algebra A)
      base (fun _ : Fin 3 => V) (Fin.castAdd 3 i)) = _
    rw [Fin.addCases_left]
  have hXg : X g = referenceUV_externalSubstitution P V := by simp only [X, Y, g, Fin.addCases_right]
  rw [hbase, hXg] at hReindex
  have hLHS := referenceUV_torusIntegratedBareCumulant_appendCoupling (r := r) L hL M h n v hv hev χ φ hφ P
  change _ = gaussianCovarianceJointCumulant C (Fin.lastCases (referenceUV_externalSubstitution P V)
    (fun i : Fin (r+q) => referenceUV_externalSubstitution P (base i))) at hLHS
  have hWord (i : I) (z : T × T) :
      W i z = referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i := by
    refine Fin.addCases (m := r+q) (n := 3) (motive := fun i =>
      W i z = referenceUV_torusMarkedLabeledWord (r := r) L hL M v χ φ z i) ?_ ?_ i
    · intro k
      have hS : Fin.castAdd 3 k ∈ S := Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
      have hkg : Fin.castAdd 3 k ≠ g := fun h => hg (h ▸ hS)
      have hkp : Fin.castAdd 3 k ≠ p := fun h => hp (h ▸ hS)
      have hkm : Fin.castAdd 3 k ≠ m := fun h => hm (h ▸ hS)
      simp only [W, ite_eq_right hkg, ite_eq_right hkp, ite_eq_right hkm, Y,
        referenceUV_torusMarkedLabeledWord, Fin.addCases_left, base]
    · intro k
      by_cases h0 : k = 0
      · subst k
        change W g z = _
        simp only [W, ite_true, referenceUV_torusMarkedLabeledWord, Fin.addCases_right,
          ρ]
      by_cases h1 : k = 1
      · subst k
        change W p z = _
        simp [W, hgp.symm, referenceUV_torusMarkedLabeledWord, Fin.addCases_right, ρ]
      have h2 : k = 2 := by
        apply Fin.ext
        have h00 : k.val ≠ 0 := fun h => h0 (Fin.ext h)
        have h11 : k.val ≠ 1 := fun h => h1 (Fin.ext h)
        have hk := k.isLt
        change k.val = 2
        omega
      subst k
      change W m z = _
      simp [W, hgm.symm, hpm.symm, referenceUV_torusMarkedLabeledWord, Fin.addCases_right, ρ]
  have hK (U : Finset I) (z : T × T) : K' U z = K U z := by
    unfold K' K referenceUV_torusMarkedLabeledCumulant
    simp_rw [hWord]
    rfl
  simp_rw [hK] at hFormal
  have hTrace (z : T × T) : K (insert m (insert p S)) z =
      referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n v χ φ P z :=
    referenceUV_torusMarkedLabeledCumulant_fullTrace_eq L hL M h n v hv hev χ φ hφ P z
  simp_rw [hTrace] at hFormal
  refine hLHS.trans (hReindex.symm.trans (hFormal.trans ?_))
  apply congrArg (fun b : Algebra d =>
    (∫ z : T × T, v (z.1-z.2) • referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n v χ φ P z) + b)
  exact referenceUV_labelAntidiagonal_sum_eq_powerset S
    (fun a b => ∫ z : T × T, v (z.1-z.2) • (K (insert p a) z * K (insert m b) z))

end TiltedIsing.Impl.RG
