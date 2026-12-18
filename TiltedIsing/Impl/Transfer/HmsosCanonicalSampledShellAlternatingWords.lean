-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellIncomingWords
import all TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # A common alternating chart for absolute sampled-shell rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Antisymmetrize the complete absolute word in its original shifted
grid basis. Fixed sources are held at their physical sites. No
translation or volume average occurs (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_alternatingAbsoluteRow
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ}
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ) (q : HmsosSampledShellAbsoluteWord Γ d) : ℂ :=
  let f := 2 * (q.1.val + 1)
  (f.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin f),
    (Equiv.Perm.sign σ : ℂ) * K ⟨q.1, q.2 ∘ σ⟩

/-- Taking the signed exterior representative preserves the physical
incoming polynomial, with any active projection in the field table. -/
theorem hmsosSampledShell_alternatingAbsoluteRow_readout
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (K : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (wave : JetLeg × Q[Γ] → GeneratorSpace d) :
    hmsosSampledShell_absoluteWordPolynomial Γ wave (hmsosSampledShell_alternatingAbsoluteRow Γ K) =
      hmsosSampledShell_absoluteWordPolynomial Γ wave K := by
  simp only [hmsosSampledShell_absoluteWordPolynomial, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  exact exterior_sum_alternating wave (fun q => K ⟨k, q⟩)

private theorem sampledAbsolute_alternatingMass_le
    {M : Type*} [Fintype M] {n : ℕ}
    (K P : (Fin n → M) → ℂ) (W : (Fin n → M) → ℝ)
    (hW : ∀ q, 0 ≤ W q) (hperm : ∀ q (σ : Equiv.Perm (Fin n)), W (q ∘ σ) = W q) :
    let A (L : (Fin n → M) → ℂ) (q : Fin n → M) :=
      (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * L (q ∘ σ)
    (∑ q, W q * ‖A K q - A P q‖) ≤ ∑ q, W q * ‖K q - P q‖ := by
  intro A
  let D (q : Fin n → M) := K q - P q
  let v : ℝ := (n.factorial : ℝ)⁻¹
  have hv : 0 ≤ v := by positivity
  have hD (q : Fin n → M) : A K q - A P q = A D q := by
    dsimp only [A, D]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hpoint (q : Fin n → M) :
      W q * ‖A D q‖ ≤ v * ∑ σ : Equiv.Perm (Fin n), W (q ∘ σ) * ‖D (q ∘ σ)‖ := by
    have h : ‖A D q‖ ≤ v * ∑ σ : Equiv.Perm (Fin n), ‖D (q ∘ σ)‖ := by
      dsimp only [A, v]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) hv
      simp only [norm_mul, firstTree_unitSign_norm, one_mul]
    simpa only [hperm, ← Finset.mul_sum, mul_left_comm (W q) v] using
      mul_le_mul_of_nonneg_left h (hW q)
  simp_rw [hD]
  refine (Finset.sum_le_sum (fun q _ => hpoint q)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hσ (σ : Equiv.Perm (Fin n)) :
      (∑ q, W (q ∘ σ) * ‖D (q ∘ σ)‖) = ∑ q, W q * ‖D q‖ := by
    let e : (Fin n → M) ≃ (Fin n → M) :=
      ⟨fun q => q ∘ σ, fun q => q ∘ σ.symm,
        fun q => funext fun i => congrArg q (σ.apply_symm_apply i),
        fun q => funext fun i => congrArg q (σ.symm_apply_apply i)⟩
    exact e.sum_comp (fun q => W q * ‖D q‖)
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

/-- A common alternating representative of the two signed rows keeps
the full norm of their defect bounded by the incoming defect norm.
The weight may include fixed source sites, as long as reordering the
field slots preserves it (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_alternatingAbsoluteRow_defect_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (K P : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (W : HmsosSampledShellAbsoluteWord Γ d → ℝ)
    (hW : ∀ q, 0 ≤ W q)
    (hperm : ∀ (k : Fin d) (q : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ])
      (σ : Equiv.Perm (Fin (2 * (k.val + 1)))), W ⟨k, q ∘ σ⟩ = W ⟨k, q⟩) :
    (∑ q, W q * ‖hmsosSampledShell_alternatingAbsoluteRow Γ K q -
        hmsosSampledShell_alternatingAbsoluteRow Γ P q‖) ≤ ∑ q, W q * ‖K q - P q‖ := by
  simp only [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro k _
  exact sampledAbsolute_alternatingMass_le (fun q => K ⟨k, q⟩) (fun q => P ⟨k, q⟩)
    (fun q => W ⟨k, q⟩) (fun q => hW ⟨k, q⟩) (hperm k)

set_option backward.isDefEq.respectTransparency false in
/-- A signed exterior coefficient specified on the vertex-ordered
representative becomes the full ordered-word coefficient after the
factorial average. The vertex order ignores flavour and derivative
labels. Repeated vertices give zero whenever the original lifted
coefficient vanishes there (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_alternatingAbsoluteRow_of_sortedVertices
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} {V : Type*} [LinearOrder V]
    (v : JetLeg × Q[Γ] → V)
    (F : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (hF : ∀ (k : Fin d) (q : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ])
      (σ : Equiv.Perm (Fin (2 * (k.val + 1)))),
      F ⟨k, q ∘ σ⟩ = (σ.sign : ℂ) * F ⟨k, q⟩)
    (hzero : ∀ q, ¬ Function.Injective (v ∘ q.2) → F q = 0) :
    let K (q : HmsosSampledShellAbsoluteWord Γ d) :=
      by classical exact if StrictMono (v ∘ q.2) then F q else 0
    ∀ q, hmsosSampledShell_alternatingAbsoluteRow Γ K q =
      (((2 * (q.1.val + 1)).factorial : ℂ)⁻¹) * F q := by
  classical
  intro K q
  rcases q with ⟨k, q⟩
  let n := 2 * (k.val + 1)
  let x : Fin n → V := v ∘ q
  let P (σ : Equiv.Perm (Fin n)) := StrictMono (x ∘ σ)
  change ((n.factorial : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
    (σ.sign : ℂ) * (if P σ then F ⟨k, q ∘ σ⟩ else 0) = _
  by_cases hx : Function.Injective x
  · let S := Finset.univ.image x
    have hc : S.card = n := by
      simp only [S, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
    let r (i : Fin n) : S := ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
    have hr : Function.Bijective r := by
      refine ⟨fun i j h => hx (congrArg Subtype.val h), ?_⟩
      rintro ⟨y, hy⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      exact ⟨i, Subtype.ext hi⟩
    let a := Equiv.ofBijective r hr
    let σ : Equiv.Perm (Fin n) := (S.orderIsoOfFin hc).toEquiv.trans a.symm
    have hσ : x ∘ σ = S.orderEmbOfFin hc := by
      funext i
      exact congrArg Subtype.val (a.apply_symm_apply (S.orderIsoOfFin hc i))
    have hp : P σ := by
      change StrictMono (x ∘ σ)
      rw [hσ]
      exact (S.orderEmbOfFin hc).strictMono
    have huniq (π : Equiv.Perm (Fin n)) (hπ : P π) : π = σ := by
      have h := Finset.orderEmbOfFin_unique hc
        (fun i => Finset.mem_image_of_mem x (Finset.mem_univ (π i))) hπ
      apply Equiv.ext
      intro i
      exact hx (congrFun (h.trans hσ.symm) i)
    rw [Finset.sum_eq_single σ _ (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left hp,
      hF, ← mul_assoc ((σ.sign : ℂ))]
    have hs : (σ.sign : ℂ) * (σ.sign : ℂ) = 1 := by
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    rw [hs, one_mul]
    intro π _ hπ
    rw [ite_eq_right (fun h => hπ (huniq π h)), mul_zero]
  · have hP (σ : Equiv.Perm (Fin n)) : ¬P σ := by
      intro h
      apply hx
      intro i j hij
      have hh : (x ∘ σ) (σ.symm i) = (x ∘ σ) (σ.symm j) := by
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hij
      exact σ.symm.injective (h.injective hh)
    have hz : F ⟨k, q⟩ = 0 := hzero _ hx
    simp only [hP, ite_false, mul_zero, Finset.sum_const_zero, hz]

end TiltedIsing.Impl.Transfer

end
