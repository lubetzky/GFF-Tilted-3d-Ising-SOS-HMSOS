-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairIntegral
import all TiltedIsing.Impl.Reference.SelectedCenteredPairArea
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import all TiltedIsing.Impl.Reference.GMT20UVKineticCoefficient
import Mathlib.Tactic

/-! # The signed order of a selected retained pair -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The occupied enumeration lists the two surviving slots in its own
order. This equivalence gives the outgoing label of each such slot. -/
@[expose] noncomputable def nativeCenteredExternalLabels
    {b t : ℕ} {f : Fin b → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t)) (hk : referenceUV_hasUniquePlacementLabels k) :
    Fin (firstTreeRoleCount (referenceUV_torusPlacedRole β k) .external) ≃ Fin t := by
  let R := referenceUV_torusPlacedRole β k
  let σ := jetKernelOneStepInputEnum f
  let E := firstTreeRoleFibreEnum R .external rfl
  let h (p : JetKernelOneStepInputSlots f) :
      R (σ p) = .external ↔ p.2 ∈ referenceUV_placedSlots k p.1 := by
    simp only [R, referenceUV_torusPlacedRole, σ,
      referenceUV_placedSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(jetKernelOneStepInputEnum f).symm_apply_apply p]
    cases h : k p.1 p.2 with
    | none => cases (β p.1 p.2).2 <;> simp
    | some a => simp
  let F : {i // R i = .external} ≃
      {p : JetKernelOneStepInputSlots f // p.2 ∈ referenceUV_placedSlots k p.1} :=
    σ.symm.subtypeEquiv (fun i => by simpa only [Equiv.apply_symm_apply] using h (σ.symm i))
  let G : {p : JetKernelOneStepInputSlots f // p.2 ∈ referenceUV_placedSlots k p.1} ≃
      Σ i, ↥(referenceUV_placedSlots k i) :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2,p.property⟩⟩
      invFun := fun p => ⟨⟨p.1,p.2.val⟩,p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (E.trans (F.trans G)).trans (referenceUV_placedSlotEquiv k hk).symm

/-- Each external occurrence in the balanced Wick order carries the
label assigned to that very slot. -/
theorem nativeCenteredExternalLabels_apply
    {b t : ℕ} {f : Fin b → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t)) (hk : referenceUV_hasUniquePlacementLabels k)
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack) :
    let R := referenceUV_torusPlacedRole β k
    let m := firstTreeRoleCount R .fastBlack
    let r := firstTreeRoleCount R .external
    let slot := (jetKernelOneStepInputEnum f).symm ∘ firstTreeBalancedRoleEnum R h
    ∀ q : Fin r, let p := slot (Fin.natAdd (m+m) q)
      k p.1 p.2 = some (nativeCenteredExternalLabels β k hk q) := by
  intro R m r slot q p
  let e := referenceUV_placedSlotEquiv k hk
  let a := nativeCenteredExternalLabels β k hk q
  have H := referenceUV_placedSlotEquiv_apply k hk a
  let forget (v : Σ i, ↥(referenceUV_placedSlots k i)) : JetKernelOneStepInputSlots f :=
    ⟨v.1, v.2.val⟩
  have he : forget (e a) = p := by
    unfold a nativeCenteredExternalLabels
    simp only [Equiv.trans_apply]
    change forget (e (e.symm _)) = p
    rw [e.apply_symm_apply]
    simp [forget, p, slot, m, firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv,
      Equiv.sigmaFiberEquiv, R]
  change k (e a).1 (e a).2.val = some a at H
  change k p.1 p.2 = some a
  change k (forget (e a)).1 (forget (e a)).2 = some a at H
  rw [he] at H
  exact H

/-- Reordering the retained vectors costs exactly an exterior sign,
independently of the position variables. -/
theorem nativeCenteredExteriorPair_sign {r d : ℕ} (p : Fin r ≃ Fin 2) :
    ∃ ε : ℤˣ, ∀ e : Fin 2 → GeneratorSpace d,
      ExteriorAlgebra.ιMulti ℂ r (e ∘ p) = (ε : ℂ) • ExteriorAlgebra.ιMulti ℂ 2 e := by
  have hr : r = 2 := by simpa only [Fintype.card_fin] using Fintype.card_congr p
  subst r
  exact ⟨Equiv.Perm.sign p, fun e => by
    simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using
      (ExteriorAlgebra.ιMulti ℂ 2 (M := GeneratorSpace d)).map_perm e p⟩

private theorem centeredPair_orderEmb_apply {m : ℕ} (z : Fin m) :
    let u : Finset (Fin (2*m)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
    let ι := u.orderEmbOfFin (nativeCenteredPairLabels_card z)
    ∀ q : Fin 2, ι q = ⟨2*z.val+q.val, by omega⟩ := by
  intro u ι
  let f (q : Fin 2) : Fin (2*m) := ⟨2*z.val+q.val, by omega⟩
  have hmem (q : Fin 2) : f q ∈ u := by
    fin_cases q <;> simp [f, u]
  have hmono : StrictMono f := fun i j h => by
    change 2*z.val+i.val < 2*z.val+j.val
    exact Nat.add_lt_add_left (show i.val < j.val from h) _
  exact fun q => congrFun (Finset.orderEmbOfFin_unique
    (nativeCenteredPairLabels_card z) hmem hmono).symm q

/-- When the two slots have the selected chirality and opposite colours
in outgoing order, their coordinate product at a fixed mode is the actual retained
pair readout. A mismatch sets the placement weight to zero. -/
theorem nativeCenteredPair_labelWeight_modeRead
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (L : ℝ) (n : ℤ × ℤ)
    (hn : n ∈ irModes (packet7InitialRadius D) L) (ζ : ℂ)
    (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let m := irDim c L
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let z : Fin m := irEquiv c L (⟨n, hn⟩, w)
    let u : Finset (Fin (2*m)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
    let ι := u.orderEmbOfFin (nativeCenteredPairLabels_card z)
    let e := fun l => Pi.basisFun ℂ (Fin (2*m)) (ι l)
    let X (l : Fin 2) := packet7C3RetainedPositionProbe c L T a (β l) (y l)
    let R := (ζ • nativeSourceProbe c L n w w)
    let χ := decide (w = 1)
    (∏ l, phiGen (X l) (ι l)) * R (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 e)) =
      if β 0 = (χ,true) ∧ β 1 = (χ,false) then R (ExteriorAlgebra.ιMulti ℂ 2 X) else 0 := by
  classical
  intro c m s T a z u ι e X R χ
  have hι₀ : ι 0 = ⟨2*z.val, by omega⟩ := centeredPair_orderEmb_apply z 0
  have hι₁ : ι 1 = ⟨2*z.val+1, by omega⟩ := centeredPair_orderEmb_apply z 1
  have hemb (v : GeneratorSpace m) (i : Fin (2*m)) : phiEmbedGen v (phiEmb m i) = v i := by
    let b := Pi.basisFun ℂ (Fin (2*m))
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b,
      Pi.basisFun_repr, Pi.basisFun_apply, phiEmbedGen_single, Pi.single_apply,
      (phiEmb m).injective.eq_iff, mul_ite, mul_one, mul_zero]
    simp
  have hphi (l : Fin 2) (p : Bool) :
      phiGen (X l) ⟨2*z.val+(if p then 1 else 0), by have hz := z.isLt; cases p <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩ =
        X l (phiIdx z p) := by
    let i : Fin (2*m) := ⟨2*z.val+(if p then 1 else 0), by
      have hz := z.isLt
      split_ifs <;> omega⟩
    change phiGen (X l) i = X l (phiEmb m i)
    have H := congrArg (fun v : Gen m => v (phiEmb m i))
      (nativeCentered_phiEmbedGen_retainedProbe c L T a (β l) (y l))
    change phiEmbedGen (phiGen (X l)) (phiEmb m i) = X l (phiEmb m i) at H
    rwa [hemb] at H
  have h0 : phiGen (X 0) (ι 0) = X 0 (phiIdx z false) := by rw [hι₀]; exact hphi 0 false
  have h1 : phiGen (X 1) (ι 1) = X 1 (phiIdx z true) := by rw [hι₁]; exact hphi 1 true
  have hzero (l : Fin 2) (p : Bool) (h : β l ≠ (χ,!p)) : X l (phiIdx z p) = 0 := by
    by_cases hp : p = (β l).2
    · rw [hp]
      exact retainedProbe_wrongOrientation c L T a (β l) (y l) z
    · have hb : p = !(β l).2 := by
        cases hβ : (β l).2 <;> cases p <;> simp_all
      have hc : χ ≠ (β l).1 := by
        intro he
        apply h
        apply Prod.ext he.symm
        cases p <;> cases hβ : (β l).2 <;> simp [hβ] at hp ⊢
      rw [hb]
      simpa only [X, z, wardRetainedPositionProbe_apply, Equiv.symm_apply_apply,
        ite_eq_right hc, χ]
  have hE : ExteriorAlgebra.ιMulti ℂ 2 e = monomialBasis m u := by
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (nativeCenteredPairLabels_card z)]
    rfl
  obtain ⟨_, hR⟩ := nativeScaledSourceProbe_phiEmbed D w L n hn ζ
  let F := ζ * ((L : ℂ)^2 * (-1))
  have hunit : R (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 e)) = F := by
    rw [hE]
    change (ζ • nativeSourceProbe c L n w w) (phiEmbed (monomialBasis m u)) = F
    rw [hR (monomialBasis m u)]
    change F * (monomialBasis m).coord u (monomialBasis m u) = F
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  rw [Fin.prod_univ_two, h0, h1, hunit]
  split_ifs with hm
  · have hz : X 0 (phiIdx z true) = 0 := hzero 0 true (by simp [hm.1])
    have hslow : phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 (fun l => phiGen (X l))) =
        ExteriorAlgebra.ιMulti ℂ 2 X := by
      rw [show phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 (fun l => phiGen (X l))) =
        ExteriorAlgebra.map phiEmbedGen (ExteriorAlgebra.ιMulti ℂ 2 (fun l => phiGen (X l))) by rfl,
        ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      exact funext fun l => nativeCentered_phiEmbedGen_retainedProbe c L T a (β l) (y l)
    rw [← hslow]
    have hc : (monomialBasis m).coord u
        (ExteriorAlgebra.ιMulti ℂ 2 (fun l => phiGen (X l))) =
        X 0 (phiIdx z false) * X 1 (phiIdx z true) := by
      have hmap : u.map (phiEmb m) = {phiIdx z false, phiIdx z true} := by
        rw [show u = {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩} from rfl,
          Finset.map_insert, Finset.map_singleton]
        rfl
      rw [← coord_phiEmbed, hslow, hmap, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
        nativeExteriorCoord_pair, hz, zero_mul, sub_zero]
      rfl
    change _ = (ζ • nativeSourceProbe c L n w w)
      (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 (fun l => phiGen (X l))))
    rw [hR (ExteriorAlgebra.ιMulti ℂ 2 (fun l => phiGen (X l))), hc]
    exact mul_comm _ _
  · by_cases h₀ : β 0 = (χ,true)
    · have h₁ : β 1 ≠ (χ,false) := fun h => hm ⟨h₀,h⟩
      rw [hzero 1 true h₁, mul_zero, zero_mul]
    · rw [hzero 0 false h₀, zero_mul, zero_mul]

/-- When the two slots have the selected chirality and opposite colours
in outgoing order, their coordinate product is the actual retained
pair readout. A mismatch sets the placement weight to zero. -/
theorem nativeCenteredPair_labelWeight_read
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let m := irDim c L
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let z : Fin m := irEquiv c L (⟨(0,0), hn⟩, w)
    let u : Finset (Fin (2*m)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
    let ι := u.orderEmbOfFin (nativeCenteredPairLabels_card z)
    let e := fun l => Pi.basisFun ℂ (Fin (2*m)) (ι l)
    let X (l : Fin 2) := packet7C3RetainedPositionProbe c L T a (β l) (y l)
    let R := nativeOutgoingProbe D g w L (j+1)
    let χ := decide (w = 1)
    (∏ l, phiGen (X l) (ι l)) * R (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 e)) =
      if β 0 = (χ,true) ∧ β 1 = (χ,false) then R (ExteriorAlgebra.ιMulti ℂ 2 X) else 0 :=
  nativeCenteredPair_labelWeight_modeRead D w L (0,0) hn (nativeDivisor D g (j+1))⁻¹ β y

end TiltedIsing.Impl.Reference.Packet7R1
