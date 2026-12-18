-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedLeafDirections
import TiltedIsing.Impl.Reference.PlaneLatticeDictionary
public import TiltedIsing.Impl.Reference.PlaneTrimLabel
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedMarkedOrders
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedLogOrder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneCarry

/-! # Conserving symbol of a signed and reanchored singleton -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters

private theorem planeColourLeaf_signed_reanchoredPerm {f : ℕ} (D : AdaptedInfraredCutoffData)
    (U : VM f 0) [IsFiniteMeasure U.variation] (col : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (τ : Equiv.Perm (Fin f)) (pin : Fin f ⊕ Fin 0) (c : ℝ)
    (β : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (hμ : ∑ k, planeRetainedMomenta β p k = 0) :
    let τ₀ := Equiv.sumCongr τ (Equiv.refl (Fin 0))
    planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) D (col ∘ τ)
      (c • U.map (fun x => referenceUV_reanchor pin (x ∘ τ₀))) (dirs ∘ τ) β p =
    (c : ℂ) * planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) D col U dirs (β ∘ τ.symm) (p ∘ τ.symm) := by
  intro τ₀
  have hc : (∀ k, planeColourOfLabel D (β k) = col (τ k)) ↔
      (∀ k, planeColourOfLabel D (β (τ.symm k)) = col k) :=
    ⟨fun h k => by simpa only [Equiv.apply_symm_apply] using h (τ.symm k),
      fun h k => by simpa only [Equiv.symm_apply_apply] using h (τ k)⟩
  by_cases h : ∀ k, planeColourOfLabel D (β k) = col (τ k)
  · simp only [planeColourLeaf, Function.comp_apply, if_pos h, if_pos (hc.mp h), planeLatticeLeaf, planeLeafSymbolTerm]
    let P := packet7C3Parameters D
    let μ := planeRetainedMomenta β p
    have hμ' : planeRetainedMomenta (β ∘ τ.symm) (p ∘ τ.symm) = μ ∘ τ₀.symm := by
      funext k
      rcases k with k | k
      · rfl
      · exact k.elim0
    change (∏ k, planeDerivFactor P (planeHalf_pos D) (μ (.inl k)) (dirs (τ k))) *
        planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P (planeHalf_pos D)
          (c • U.map (fun x => referenceUV_reanchor pin (x ∘ τ₀))) μ = _
    rw [planeLeafReadout_signed_reanchoredPerm P (planeHalf_pos D) U τ₀ pin c μ hμ]
    change _ = (c : ℂ) * ((∏ k, planeDerivFactor P (planeHalf_pos D)
        (planeRetainedMomenta (β ∘ τ.symm) (p ∘ τ.symm) (.inl k)) (dirs k)) *
        planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P (planeHalf_pos D)
          U (planeRetainedMomenta (β ∘ τ.symm) (p ∘ τ.symm)))
    have hProd := Equiv.prod_comp τ
      (fun k => planeDerivFactor P (planeHalf_pos D) (μ (.inl (τ.symm k))) (dirs k))
    rw [hμ']
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hProd
    rw [hProd]
    change _ = (c : ℂ) * ((∏ k, planeDerivFactor P (planeHalf_pos D) (μ (.inl (τ.symm k))) (dirs k)) *
      planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P (planeHalf_pos D) U (μ ∘ τ₀.symm))
    ring
  · simp only [planeColourLeaf, Function.comp_apply, if_neg h, if_neg (mt hc.mpr h), mul_zero]

/-- Antisymmetrizing the singleton symbol cancels its ordering sign.
The common reanchoring contributes the unit phase at conserving momenta. -/
theorem planeLabelTerm_signed_reanchoredPerm {f : ℕ} (D : AdaptedInfraredCutoffData)
    (U : VM f 0) [IsFiniteMeasure U.variation] (col : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (τ : Equiv.Perm (Fin f)) (pin : Fin f ⊕ Fin 0)
    (β : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (hp : ∑ k, jetLabelSign (β k) • p k = 0) :
    let τ₀ := Equiv.sumCongr τ (Equiv.refl (Fin 0))
    let V := (Equiv.Perm.sign τ : ℝ) • U.map (fun x => referenceUV_reanchor pin (x ∘ τ₀))
    planeLabelTerm D (fun _ : Unit => f) (fun _ => col ∘ τ) (fun _ => dirs ∘ τ) (fun _ => V) f () β p =
    planeLabelTerm D (fun _ : Unit => f) (fun _ => col) (fun _ => dirs) (fun _ => U) f () β p := by
  classical
  intro τ₀ V
  simp only [planeLabelTerm, dite_true, Fin.cast_eq_self]
  let A (σ : Equiv.Perm (Fin f)) :=
    (Equiv.Perm.sign σ : ℂ) * planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) D col U dirs
      (β ∘ σ) (p ∘ σ)
  refine (Finset.sum_congr rfl (fun σ _ => ?_)).trans (Equiv.sum_comp (Equiv.mulRight τ⁻¹) A)
  have hσ : ∑ k, jetLabelSign (β (σ k)) • p (σ k) = 0 :=
    (Equiv.sum_comp σ (fun k => jetLabelSign (β k) • p k)).trans hp
  change (Equiv.Perm.sign σ : ℂ) * planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) D
    (col ∘ τ) V (dirs ∘ τ) (β ∘ σ) (p ∘ σ) = A (σ * τ⁻¹)
  have hμ : ∑ k, planeRetainedMomenta (β ∘ σ) (p ∘ σ) k = 0 := by
    unfold planeRetainedMomenta
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Function.comp_apply]
    rw [← referenceWickCenterMomentum_sum, hσ,referenceWickCenterMomentum_zero]
  rw [planeColourLeaf_signed_reanchoredPerm D U col dirs τ pin (Equiv.Perm.sign τ : ℝ)
    (β ∘ σ) (p ∘ σ) hμ]
  have hSign : (Equiv.Perm.sign (σ * τ⁻¹) : ℂ) =
      (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) := by
    rw [map_mul,Equiv.Perm.sign_inv,Units.val_mul,Int.cast_mul]
  simp only [A, Complex.ofReal_intCast, hSign, mul_assoc]
  rfl

/-- On the conserving region of the reference kernel, a neutral carried
word has the same symbol after the pairless signed reanchoring. Terms
with mismatched colours vanish before the reanchoring identity is used. -/
theorem planeLabelTerm_signed_reanchoredPerm_of_neutral {f : ℕ} (D : AdaptedInfraredCutoffData)
    (U : VM f 0) [IsFiniteMeasure U.variation] (col : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (τ : Equiv.Perm (Fin f)) (pin : Fin f ⊕ Fin 0)
    (β : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (hNeutral : PlaneFlavourNeutral D col)
    (hCons : ∑ k, infraredPhysicalMomenta D.shell.p β p k = 0) :
    let τ₀ := Equiv.sumCongr τ (Equiv.refl (Fin 0))
    let V := (Equiv.Perm.sign τ : ℝ) • U.map (fun x => referenceUV_reanchor pin (x ∘ τ₀))
    planeLabelTerm D (fun _ : Unit => f) (fun _ => col ∘ τ) (fun _ => dirs ∘ τ) (fun _ => V) f () β p =
    planeLabelTerm D (fun _ : Unit => f) (fun _ => col) (fun _ => dirs) (fun _ => U) f () β p := by
  classical
  intro τ₀ V
  simp only [planeLabelTerm, dite_true, Fin.cast_eq_self]
  let F (σ : Equiv.Perm (Fin f)) :=
    (Equiv.Perm.sign σ : ℂ) * planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) D col U dirs
      (β ∘ σ) (p ∘ σ)
  refine (Finset.sum_congr rfl (fun σ _ => ?_)).trans (Equiv.sum_comp (Equiv.mulRight τ⁻¹) F)
  change (Equiv.Perm.sign σ : ℂ) * planeColourLeaf (r := 0) (f := fun _ => f) (v := 0) D
    (col ∘ τ) V (dirs ∘ τ) (β ∘ σ) (p ∘ σ) = F (σ * τ⁻¹)
  by_cases h : ∀ k, planeColourOfLabel D (β (σ k)) = col (τ k)
  · have hNeutral' : PlaneFlavourNeutral D (col ∘ τ) :=
      (Equiv.sum_comp τ (fun k => referenceFlavorCharge (labelOfColour D (col k)))).trans hNeutral
    have hμ := planeRetainedMomenta_sum_eq_zero D (col ∘ τ) hNeutral' σ β p hCons h
    rw [planeColourLeaf_signed_reanchoredPerm D U col dirs τ pin (Equiv.Perm.sign τ : ℝ)
      (β ∘ σ) (p ∘ σ) hμ]
    have hSign : (Equiv.Perm.sign (σ * τ⁻¹) : ℂ) =
        (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) := by
      rw [map_mul,Equiv.Perm.sign_inv,Units.val_mul,Int.cast_mul]
    simp only [F, Complex.ofReal_intCast, hSign, mul_assoc]
    rfl
  · have hn : ¬ ∀ k, planeColourOfLabel D (β ((σ*τ⁻¹) k)) = col k := by
      intro hk
      apply h
      intro k
      have ht := hk (τ k)
      change planeColourOfLabel D (β (σ (τ.symm (τ k)))) = col (τ k) at ht
      simpa only [Equiv.symm_apply_apply] using ht
    simp only [F,planeColourLeaf,Function.comp_apply,ite_eq_right h,ite_eq_right hn,mul_zero]

private theorem planeLabelTerm_signed_reanchoredPerm_cast
    {n f : ℕ} (h : n = f) (D : AdaptedInfraredCutoffData) (U : VM f 0) [IsFiniteMeasure U.variation]
    (col : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (τ : Equiv.Perm (Fin n)) (pin : Fin n ⊕ Fin 0)
    (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) (hNeutral : PlaneFlavourNeutral D col)
    (hCons : ∑ k, infraredPhysicalMomenta D.shell.p β p k = 0) :
    let out (x : Pos f 0) (k : Fin n ⊕ Fin 0) :=
      k.elim (fun a => x (.inl (Fin.cast h (τ a)))) Fin.elim0
    let col' (a : Fin n) := col (Fin.cast h (τ a))
    let dirs' (a : Fin n) := dirs (Fin.cast h (τ a))
    let V := (Equiv.Perm.sign τ : ℂ) • U.map (referenceUV_reanchor pin ∘ out)
    planeLabelTerm D (fun _ : Unit => n) (fun _ => col') (fun _ => dirs') (fun _ => V) N () β p =
    planeLabelTerm D (fun _ : Unit => f) (fun _ => col) (fun _ => dirs) (fun _ => U) N () β p := by
  subst n
  by_cases hN : f = N
  · subst N
    dsimp only
    have hOut (x : Pos f 0) :
        (fun k : Fin f ⊕ Fin 0 => k.elim (fun a => x (.inl (τ a))) Fin.elim0) =
          x ∘ Equiv.sumCongr τ (Equiv.refl (Fin 0)) := by
      funext k
      rcases k with k | k
      · rfl
      · exact k.elim0
    have hMap : (referenceUV_reanchor pin ∘
        (fun (x : Pos f 0) k => k.elim (fun a => x (.inl (τ a))) Fin.elim0)) =
        (fun x => referenceUV_reanchor pin (x ∘ Equiv.sumCongr τ (Equiv.refl (Fin 0)))) :=
      funext fun x => congrArg (referenceUV_reanchor pin) (hOut x)
    simp only [Fin.cast_eq_self,hMap,← Complex.ofReal_intCast,Complex.coe_smul]
    exact planeLabelTerm_signed_reanchoredPerm_of_neutral D U col dirs τ pin β p hNeutral hCons
  · simp only [planeLabelTerm,dite_eq_right hN]

/-- The pairless grouped cut carries the signed symbol of the incoming
neutral word on conserving momenta. This is the actual reordered and
reanchored cut used by both grouped plane recurrences. -/
theorem finiteWindowGroupedOrdinaryPlaneCarry_symbol_eq_of_neutral_or_zero
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (p : FiniteWindowGroupedCutIndex 0) (hK : (finiteWindowGroupedCut p.1 p.2).pairs = 0)
    (hFin : IsFiniteMeasure (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0).variation)
    (hNeutral : PlaneFlavourNeutral D (Prod.fst ∘ (p.1 0).2) ∨ U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0 = 0)
    (N : ℕ) (β : Fin N → Fin 4) (k : Fin N → ℝ × ℝ)
    (hCons : ∑ l, infraredPhysicalMomenta D.shell.p β k l = 0) :
    let K := finiteWindowGroupedCut p.1 p.2
    let dirs (i : Fin 1) := selectedPlaneDirections ∘ (p.1 i).2
    let u := U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0
    let v := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p
    planeLabelTerm D (fun _ : Unit => K.degree) (fun _ => K.colors) (fun _ => K.directions dirs) (fun _ => v) N () β k =
    planeLabelTerm D (fun _ : Unit => (p.1 0).1.val) (fun _ => Prod.fst ∘ (p.1 0).2) (fun _ => dirs 0)
      (fun _ => u) N () β k := by
  intro K dirs u v
  let X (i : Fin 1) := U (p.1 i).1.val 0 (p.1 i).2 Fin.elim0
  letI (i : Fin 1) : IsFiniteMeasure (X i).variation := by
    rw [Fin.eq_zero i]
    exact hFin
  have hd : K.degree = (p.1 0).1.val := by
    rw [K.degree_eq, Fin.sum_univ_one, K.slots_eq_univ_of_pairs_eq_zero hK 0]
    simp
  obtain ⟨π,hsign,hπ⟩ := K.wickSign_plane_oneVertex_of_pairs_eq_zero hK hd
  have hDirs : K.directions dirs = fun a => dirs 0 (Fin.cast hd (π a)) := by
    funext a
    rw [← hπ]
    unfold NativePositionRetainedSubset.directions
    generalize K.pick (.inr (.inr a)) = t
    obtain ⟨i,k⟩ := t
    obtain rfl := Fin.eq_zero i
    rfl
  have hColors : K.colors = fun a => (Prod.fst ∘ (p.1 0).2) (Fin.cast hd (π a)) := by
    funext a
    rw [← hπ]
    unfold NativePositionRetainedSubset.colors
    generalize K.pick (.inr (.inr a)) = t
    obtain ⟨i,k⟩ := t
    obtain rfl := Fin.eq_zero i
    rfl
  let out (x : Pos (p.1 0).1.val 0) (l : Slots K.degree 0) :=
    l.elim (fun a => x (.inl (Fin.cast hd (π a)))) Fin.elim0
  let pin : Slots K.degree 0 := .inl ⟨0,K.degree_pos⟩
  have hV : v = (Equiv.Perm.sign π : ℂ) • u.map (referenceUV_reanchor pin ∘ out) := by
    unfold v finiteWindowGroupedOrdinaryCutAt
    simp only [Nat.cast_zero,zero_add,inv_one]
    rw [planeSingleton_coefficient_eq_native K hK D z j dirs X]
    simpa only [hsign,hπ,pin,out] using K.coefficient_plane_oneVertex_of_pairs_eq_zero hK D 0 j dirs X
  rcases hNeutral with hNeutral | hz
  · rw [hV,hColors,hDirs]
    exact planeLabelTerm_signed_reanchoredPerm_cast hd D u _ _ π pin N β k hNeutral hCons
  · have hu : u = 0 := hz
    have hv : v = 0 := by rw [hV,hu]; simp
    exact (planeLabelTerm_of_zero D (fun _ : Unit => K.degree) (fun _ => K.colors)
      (fun _ => K.directions dirs) (fun _ => v) N () hv β k).trans
      (planeLabelTerm_of_zero D (fun _ : Unit => (p.1 0).1.val) (fun _ => Prod.fst ∘ (p.1 0).2)
        (fun _ => dirs 0) (fun _ => u) N () hu β k).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
