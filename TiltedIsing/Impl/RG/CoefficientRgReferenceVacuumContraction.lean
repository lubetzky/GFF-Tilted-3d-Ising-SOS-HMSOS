-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceGridVacuum
public import TiltedIsing.Impl.RG.CoefficientRgReferenceVacuumReserve
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBalance
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport
import TiltedIsing.Impl.RG.JetKernelOneStepInputScaling
import Mathlib.Tactic

/-! # Complete-word factorials in the vacuum contraction -/

public section

open Classical
open scoped InnerProductSpace

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem referenceVacuumWord_length {r N : ℕ} (f : Fin r → ℕ)
    (σ : Fin N ≃ Fin (Fintype.card (JetKernelOneStepInputSlots (fun i => f i + 2))))
    (i : Fin r) :
    ((firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => f i + 2)) σ).words i).length =
      f i + 2 := by
  simp only [firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputWords,
    List.length_map, List.length_ofFn]

set_option backward.isDefEq.respectTransparency false in
private theorem referenceVacuumColor_reindex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) {m r : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (f : Fin (r + 1) → ℕ) (u : FiniteVolumeJetChart Γ)
    (color : (i : Fin (r + 1)) → Fin (f i + 2) → Bool)
    (heven : ∀ i, Even (f i + 2)) :
    let S := referenceVacuumSelection f
    let role := jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (color i j))
    ∀ (hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack),
      let q := firstTreeRoleCount role .fastBlack
      let hn : firstTreeRoleCount role .external = 0 := by
        rw [jetKernelOneStepInputRole_external_count]; simp
      let σ := (finCongr (congrArg (fun n => q + q + n) hn.symm)).trans
        (firstTreeBalancedRoleEnum role hb)
      let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => f i + 2)) σ
      let hlen : ∀ i, (F.words i).length = f i + 2 := referenceVacuumWord_length f σ
      let K (i : Fin (r + 1)) (α : Fin (F.words i).length → JetLeg)
          (x : Fin (F.words i).length → Q[Γ]) :=
        finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i) (color i)
          (α ∘ Fin.cast (hlen i).symm) (x ∘ Fin.cast (hlen i).symm)
      (∑ y, grassmannScalarPart 0
        (finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w
          (fun _ => (0 : GeneratorSpace 0)) f (fun _ => u) S color y)) =
        ((r + 1).factorial : ℂ)⁻¹ *
          jetKernelOneStepNormalizedContraction F (fun l z => C (b l) (w z)) K
            Fin.elim0 Fin.elim0 := by
  intro S role hb q hn σ F hlen K
  let slot := jetKernelOneStepInputEnum (fun i => f i + 2)
  let X := JetLeg × Q[Γ]
  let e := (σ.trans slot.symm)
  let E : (Fin (q + q + 0) → X) ≃ ((i : Fin (r + 1)) → Fin (f i + 2) → X) :=
    (Equiv.piCongrLeft' (fun _ => X) e).trans (Equiv.piCurry (fun _ _ => X))
  have hword (i : Fin (r + 1)) (j : Fin (F.words i).length) :
      (F.words i).get j = σ.symm (slot ⟨i, Fin.cast (hlen i) j⟩) := by
    simp only [F, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    rfl
  have hc (coord : Fin (Fintype.card (JetKernelOneStepInputSlots (fun i => f i + 2))) → X) :
      grassmannScalarPart 0 (finiteVolumeBBFChoicePolynomial C
        (jetKernelOneStepInputFamily (fun i => f i + 2)) role hb (b ∘ coord) (w ∘ coord)
        (fun _ => (0 : GeneratorSpace 0))) =
      renormalizedVertexCumulant F (fun i j =>
        C (b (coord (σ (Fin.castAdd 0 (Fin.castAdd q i)))))
          (w (coord (σ (Fin.castAdd 0 (Fin.natAdd q j)))))) := by
    rw [renormalizedVertexCumulant_eq_forest F (fun i => (hlen i).symm ▸ heven i)]
    unfold finiteVolumeBBFChoicePolynomial
    let a := jetKernelOneStepInputFamily (fun i => f i + 2)
    let occ := Fintype.card (JetKernelOneStepInputSlots (fun i => f i + 2))
    let pair (n : ℕ) (σ : Fin (q + q + n) ≃ Fin occ) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => C (b (coord (σ (Fin.castAdd n (Fin.castAdd q i)))))
        (w (coord (σ (Fin.castAdd n (Fin.natAdd q j)))))
    let tree (n : ℕ) (σ : Fin (q + q + n) ≃ Fin occ) :=
      gaussianMarkedTreeCoefficient (firstTreeOccurrenceRelabel a σ) id id
        (renormalizedExternalVectors n) (pair n σ) (renormalizedExternalMonomial n)
    have hzero (n : ℕ) (hn : n = 0) (σ : Fin (q + q + n) ≃ Fin occ) :
        grassmannScalarPart 0 (tree n σ •
          ExteriorAlgebra.ιMulti ℂ n (fun _ => (0 : GeneratorSpace 0))) =
        tree 0 ((finCongr (congrArg (fun m => q + q + m) hn.symm)).trans σ) := by
      subst n
      rw [ExteriorAlgebra.ιMulti_zero_apply]
      simp only [grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply, map_smul,
        map_one, smul_eq_mul, mul_one]
      rfl
    exact hzero _ hn (firstTreeBalancedRoleEnum role hb)
  rw [← E.sum_comp]
  unfold jetKernelOneStepNormalizedContraction jetKernelOneStepDatumNormalization
  simp only [Nat.factorial_zero, Nat.cast_one, one_div, hlen]
  rw [jetKernelOneStepContraction, tsum_fintype, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only [finiteVolumeBBFSelectionPolynomial]
  rw [dite_eq_left hb, map_smul, smul_eq_mul]
  let coord k := E z (slot.symm k).1 (slot.symm k).2
  change _ * grassmannScalarPart 0
    (finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => f i + 2))
      role hb (b ∘ coord) (w ∘ coord) (fun _ => (0 : GeneratorSpace 0))) = _
  rw [hc coord]
  have hE (j : Fin (q + q + 0)) :
      E z (slot.symm (σ j)).1 (slot.symm (σ j)).2 = z j := by
    change z (e.symm (e j)) = _
    rw [Equiv.symm_apply_apply]
  have hp (i : Fin (r + 1)) (j : Fin (f i + 2)) :
      E z i j = z (σ.symm (slot ⟨i, j⟩)) := by
    change z (e.symm ⟨i, j⟩) = _
    rfl
  have hz : jetKernelOneStepOccurrences z
      (Fin.elim0 : Fin 0 → JetLeg) (Fin.elim0 : Fin 0 → Q[Γ]) = z := by
    funext j
    exact Fin.append_left _ _ j
  have hpair :
      (fun i j => C (b (coord (σ (Fin.castAdd 0 (Fin.castAdd q i)))))
          (w (coord (σ (Fin.castAdd 0 (Fin.natAdd q j)))))) =
        jetKernelOneStepCovariance (fun l z => C (b l) (w z)) z := by
    funext i j
    dsimp only [coord]
    rw [hE, hE]
    rfl
  have hinput (i : Fin (r + 1)) :
      K i (fun j => (z ((F.words i).get j)).1) (fun j => (z ((F.words i).get j)).2) =
        finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i) (color i)
          (fun j => (E z i j).1) (fun j => (E z i j).2) := by
    dsimp only [K]
    have hslot (j : Fin (f i + 2)) :
        z ((F.words i).get (Fin.cast (hlen i).symm j)) = E z i j := by
      rw [hword, Fin.cast_cast, Fin.cast_eq_self, hp]
    congr 1
    · funext j
      exact congrArg Prod.fst (hslot j)
    · funext j
      exact congrArg Prod.snd (hslot j)
  rw [hpair, hz]
  simp only [jetKernelOneStepInputProduct, hinput, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  ring

/-- The unit covariance scaling of a fully integrated word gives one
factor of the integrated-field weight per occurrence. The normalization
retains the original ordered-word factorials. -/
theorem coefficientRgReferenceVacuum_rescale
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) {r q : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (f : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = f i + 2)
    (heven : ∀ i, Even (f i + 2))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (u : FiniteVolumeJetChart Γ) (color : (i : Fin (r + 1)) → Fin (f i + 2) → Bool) :
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → Q[Γ]) :=
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i) (color i)
        (α ∘ Fin.cast (hlen i).symm) (x ∘ Fin.cast (hlen i).symm)
    let U (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → Q[Γ]) :=
      finiteVolumeBBFRescaledInput Γ τ κ s u (f i) (color i)
        (α ∘ Fin.cast (hlen i).symm) (x ∘ Fin.cast (hlen i).symm)
    let G (l m : JetLeg × Q[Γ]) :=
      ((cΓ * s * s ^ (l.1.2.order + m.1.2.order) : ℝ) : ℂ) * g l m
    jetKernelOneStepNormalizedContraction a G K Fin.elim0 Fin.elim0 =
      (∏ i, ((Real.sqrt cΓ / ρ : ℝ) : ℂ) ^ (f i + 2)) *
        jetKernelOneStepNormalizedContraction a g U Fin.elim0 Fin.elim0 := by
  intro K U G
  let c : ℝ := Real.sqrt cΓ * Real.sqrt s
  let t (l : JetLeg) : ℂ := (c : ℂ) * (s : ℂ) ^ l.2.order
  have ht (l : JetLeg) : t l ≠ 0 := by
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr hcΓ) (Real.sqrt_pos.mpr hs)).ne'
    · exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  have hc : c ^ 2 = cΓ * s := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt hcΓ.le, Real.sq_sqrt hs.le]
  have hG (l m : JetLeg × Q[Γ]) : G l m = t l.1 * t m.1 * g l m := by
    unfold G t
    rw [pow_add, ← hc]
    push_cast
    ring
  have hG' : (fun l m => (t l.1)⁻¹ * (t m.1)⁻¹ * G l m) = g := by
    funext l m
    rw [hG, ← mul_assoc, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero (ht _) (ht _)), one_mul]
  have hU (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → Q[Γ]) :
      (∏ j, t (α j)) * K i α x =
        ((Real.sqrt cΓ / ρ : ℝ) : ℂ) ^ (f i + 2) * U i α x := by
    have horder : jetWordOrder (α ∘ Fin.cast (hlen i).symm) = jetWordOrder α :=
      (Fin.castOrderIso (hlen i).symm).toEquiv.sum_comp (fun j => (α j).2.order)
    unfold U
    rw [finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ ρ s hρ hs u _ (heven i),
      horder, show finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i) (color i)
        (α ∘ Fin.cast (hlen i).symm) (x ∘ Fin.cast (hlen i).symm) = K i α x from rfl]
    simp only [t, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hlen, Finset.prod_pow_eq_pow_sum, jetWordOrder]
    dsimp only [c]
    push_cast
    rw [div_pow, mul_pow]
    have hρ' : (ρ : ℂ) ^ (f i + 2) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ.ne')
    field_simp
  have h := jetKernelOneStepContraction_row_transport a (fun i => (hlen i).symm ▸ heven i)
    G K t ht (Fin.elim0 : Fin 0 → JetLeg) (Fin.elim0 : Fin 0 → Q[Γ])
  rw [hG'] at h
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h
  calc
    _ = jetKernelOneStepNormalizedContraction a g
          (fun i α x => (∏ j, t (α j)) * K i α x) Fin.elim0 Fin.elim0 :=
      congrArg (jetKernelOneStepDatumNormalization a * ·) h.symm
    _ = _ := by
      simp_rw [hU]
      exact jetKernelOneStepNormalizedContraction_input_smul _ _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- At a complete degree vector, the absolute vacuum coefficient is
controlled by the same quotient input masses as the positive-degree
shell. The volume factor comes from the missing exterior anchor
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceVacuumDegree_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (A B : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hcΓ : 0 < cΓ) (hlam : 0 ≤ lam) (hreserve : 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    {m r : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (hC : (fun l z => C (b l) (w z)) = fun l z =>
      ((cΓ * s * s ^ (l.1.2.order + z.1.2.order) : ℝ) : ℂ) * g l z)
    (f : Fin (r + 1) → ℕ) (u : FiniteVolumeJetChart Γ)
    (hu : FiniteVolumeJetChart.Balanced u) :
    ‖coefficientRgReferenceVacuumDegree Γ τ κ ρ s C b w f u‖ ≤
      (Fintype.card Q[Γ] : ℝ) * s ^ 2 * (lam / 2) ^ r *
        ∏ i, finiteVolumeJetChartDegreeMass Γ u (f i) := by
  let S := referenceVacuumSelection f
  let colorMass (color : (i : Fin (r + 1)) → Fin (f i + 2) → Bool) :=
    ∏ i, finiteVolumeJetChartColorMass Γ u (f i) (color i)
  let c := (Fintype.card Q[Γ] : ℝ) * s ^ 2 * (lam / 2) ^ r
  let term (color : (i : Fin (r + 1)) → Fin (f i + 2) → Bool) :=
    ∑ y, grassmannScalarPart 0 (finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w
      (fun _ => (0 : GeneratorSpace 0)) f (fun _ => u) S color y)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hm (color) : 0 ≤ colorMass color := by
    apply Finset.prod_nonneg
    intro i _
    unfold finiteVolumeJetChartColorMass
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      by split_ifs <;> positivity))
  have hterm (color) : ‖term color‖ ≤ c * colorMass color := by
    have ht₀ : 0 ≤ Real.sqrt cΓ / ρ := by positivity
    by_cases heven : ∀ i, Even (f i + 2)
    · let role := jetKernelOneStepInputRole S
        (fun i j => jetKernelOneStepColorRepresentative (color i j))
      by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
      · let q := firstTreeRoleCount role .fastBlack
        have hn : firstTreeRoleCount role .external = 0 := by
          rw [jetKernelOneStepInputRole_external_count]
          exact Finset.sum_const_zero
        let σ := (finCongr (congrArg (fun n => q + q + n) hn.symm)).trans
          (firstTreeBalancedRoleEnum role hb)
        let F := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => f i + 2)) σ
        let hlen := referenceVacuumWord_length f σ
        have hbnd := coefficientRgReferenceVacuum_contraction_le Γ F f hlen heven τ hτ g ht A B
          hg hA hB κ s lam (Real.sqrt cΓ / ρ) hκ hs hlam ht₀ hreserve hline (fun _ => u) color
        have hx := referenceVacuumColor_reindex Γ τ κ ρ s C b w f u color heven hb
        change ‖∑ y, grassmannScalarPart 0 (finiteVolumeBBFSelectionPolynomial Γ τ κ ρ s C b w
          (fun _ => (0 : GeneratorSpace 0)) f (fun _ => u) (referenceVacuumSelection f) color y)‖ ≤ _
        rw [hx, hC, coefficientRgReferenceVacuum_rescale Γ τ κ ρ s cΓ hρ hs hcΓ F f hlen heven g u color]
        simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_prod, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg ht₀]
        rw [← mul_assoc, mul_comm (((r + 1).factorial : ℝ)⁻¹), ← div_eq_mul_inv]
        exact hbnd
      · have hz : term color = 0 := by
          apply Finset.sum_eq_zero
          intro y _
          dsimp only [finiteVolumeBBFSelectionPolynomial]
          rw [dite_eq_right hb, smul_zero, map_zero]
        rw [hz, norm_zero]
        exact mul_nonneg hc (hm color)
    · push Not at heven
      obtain ⟨i, hi⟩ := heven
      have hz : term color = 0 := by
        apply Finset.sum_eq_zero
        intro y _
        have hnon : ¬ InfraredBalancedLabels (fun j => (y i j).1.1) := by
          intro h
          obtain ⟨k, hk⟩ := infraredBalancedLabels_even _ h
          exact hi ⟨k, by omega⟩
        have hz : finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (f i) (color i)
            (fun j => (y i j).1) (fun j => (y i j).2) = 0 := by
          simp [finiteVolumeBBFPhysicalInput, finiteVolumeJetChartDecode, hu (f i) _ hnon]
        have hprod : (∏ k, ((f k + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput
            Γ τ κ ρ s u (f k) (color k) (fun j => (y k j).1) (fun j => (y k j).2)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, mul_zero])
        simp only [finiteVolumeBBFSelectionPolynomial, hprod, mul_zero, zero_smul, map_zero]
      rw [hz, norm_zero]
      exact mul_nonneg hc (hm color)
  change ‖∑ color, term color‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun color _ => hterm color)).trans_eq ?_)
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  simp only [c, finiteVolumeJetChartColorMass_sum]

set_option backward.isDefEq.respectTransparency false in
/-- The actual finite-grid vacuum is absolutely summable on the
reserved shell ball. The volume enters the magnitude of the bound,
while the activity radius comes from the quotient chart alone
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceGridVacuum_summable_of_reservedShell
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hcΓ : 0 < cΓ) (hlam : 0 ≤ lam) (hreserve : 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (u : FiniteVolumeJetChart Γ)
    (hu : FiniteVolumeJetChart.Balanced u) (hsmall : lam * ‖u‖ ≤ 1) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let G := finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)
    ∀ (_ : ∀ w z, ‖τ w z‖ = 1)
      (A B : JetLeg × Q[Γ] → H) (_ : ∀ l m, G l m = ⟪A l, B m⟫_ℂ)
      (_ : ∀ l, ‖A l‖ ≤ 1) (_ : ∀ l, ‖B l‖ ≤ 1)
      (_ : ∀ l m, (∑' x, ‖G (l, x) (m, 0)‖ *
        finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2),
      Summable (fun r => ‖grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient
        (finiteVolumeBBFGridCovariance Γ τ grid g) P
        (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u) r)‖) := by
  intro τ G hτ A B hg hA hB hline
  let D := finiteVolumeJetChartDegreeMass Γ u
  have hD := finiteVolumeJetChartDegreeMass_tsum Γ u
  have hDₙ (k : ℕ) : 0 ≤ D k := finiteVolumeJetChartDegreeMass_nonneg Γ u k
  have hcap : (∑ k : Fin (2 * d), D k.val) ≤ ‖u‖ := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (hD.1.sum_le_tsum _ (fun i _ => hDₙ i)).trans_eq hD.2
  have htrans t (l m : JetLeg × Q[Γ]) :
      G (l.1, l.2 + t) (m.1, m.2 + t) = G l m := by
    simp only [G, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hrow (k : ℕ) (α : Fin (k + 2) → JetLeg)
      (hα : ¬ InfraredBalancedLabels (fun j => (α j).1)) (x : Fin (k + 1) → Q[Γ]) :
      finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0 := by
    rw [finiteVolumeJetChartDecode, hu k _ hα, zero_div]
  have hminor : Summable (fun r : ℕ => (Fintype.card Q[Γ] : ℝ) * s ^ 2 * ‖u‖ *
      (lam * ‖u‖ / 2) ^ r) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  apply (summable_nat_add_iff 1).mp
  refine hminor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
  rw [coefficientRgReferenceGridVacuum_eq_sum Γ p θ hθ g grid site κ ρ s cΓ hs hcΓ P u hrow r]
  let a := Fintype.equivFin (JetLeg × Q[Γ])
  let C := Matrix.of fun i j =>
    let l := a.symm i
    let m := a.symm j
    ((cΓ * s * s ^ (l.1.2.order + m.1.2.order) : ℝ) : ℂ) * G l m
  have hC : (fun l z => C (a l) (a z)) = fun l z =>
      ((cΓ * s * s ^ (l.1.2.order + z.1.2.order) : ℝ) : ℂ) * G l z := by
    funext l z
    simp only [C, Matrix.of_apply, Equiv.symm_apply_apply]
  let c := (Fintype.card Q[Γ] : ℝ) * s ^ 2 * (lam / 2) ^ r
  change ‖∑ f : Fin (r + 1) → Fin (2 * d),
    coefficientRgReferenceVacuumDegree Γ τ κ ρ s C a a (fun i => (f i).val) u‖ ≤ _
  calc
    _ ≤ ∑ f : Fin (r + 1) → Fin (2 * d), c * ∏ i, D (f i).val :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun f _ =>
        coefficientRgReferenceVacuumDegree_le Γ τ hτ G htrans A B hg hA hB κ ρ s cΓ lam
          hκ hρ hs hcΓ hlam hreserve hline C a a hC (fun i => (f i).val) u hu))
    _ = c * (∑ k : Fin (2 * d), D k.val) ^ (r + 1) := by
      rw [← Finset.mul_sum]
      congr 1
      refine (Fintype.prod_sum (fun (_ : Fin (r + 1)) (k : Fin (2 * d)) => D k.val)).symm.trans ?_
      simp
    _ ≤ c * ‖u‖ ^ (r + 1) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => hDₙ k.val) hcap _) (by dsimp [c]; positivity)
    _ = _ := by rw [pow_succ]; simp only [c, div_pow, mul_pow]; ring

end TiltedIsing.Impl.RG
