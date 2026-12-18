-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceQuarterTurnModes
import all TiltedIsing.Impl.RG.O4ReferenceQuarterTurnModes
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Signed exterior coordinates under the S5 quarter-turn

The phase-weighted permutation preserves exterior degree. The ordered
two-leg coordinate accounts for the relative order of the two rotated
indices, so its multiplier is precisely the chiral phase.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private noncomputable def turnAlgebra {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ) :
    Alg m →ₐ[ℂ] Alg m := ExteriorAlgebra.map (o4TurnGenerators E phase)

private def turnFieldSlot {m : ℕ} (x : Bool × Fin m × Bool) : Fin (4*m) :=
  if x.1 then xiIdx x.2.1 x.2.2 else phiIdx x.2.1 x.2.2

private theorem turnFieldSlot_bijective (m : ℕ) :
    Function.Bijective (@turnFieldSlot m) := by
  constructor
  · rintro ⟨b,a,p⟩ ⟨b',a',p'⟩ h
    cases b <;> cases b' <;> simp only [turnFieldSlot, Bool.false_eq_true,
      ite_false, ite_true] at h
    · obtain ⟨rfl,rfl⟩ := phiIdx_inj.mp h
      rfl
    · exact (notInPhi a' p' (h ▸ inPhi a p)).elim
    · exact (notInPhi a p (h.symm ▸ inPhi a' p')).elim
    · obtain ⟨rfl,rfl⟩ := xiIdx_inj.mp h
      rfl
  · intro i
    obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := gen_cases i
    · exact ⟨(false,a,p),rfl⟩
    · exact ⟨(true,a,p),rfl⟩

private noncomputable def turnFieldEquiv (m : ℕ) : (Bool × Fin m × Bool) ≃ Fin (4*m) :=
  Equiv.ofBijective turnFieldSlot (turnFieldSlot_bijective m)

private noncomputable def turnFieldIndex {m : ℕ} (E : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (4*m)) :=
  (turnFieldEquiv m).symm.trans
    ((Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodCongr E (Equiv.refl Bool))).trans (turnFieldEquiv m))

private theorem turnFieldIndex_slot {m : ℕ} (E : Equiv.Perm (Fin m))
    (b : Bool) (a : Fin m) (p : Bool) :
    turnFieldIndex E (turnFieldSlot (b,a,p)) = turnFieldSlot (b,E a,p) := by
  change turnFieldIndex E (turnFieldEquiv m (b,a,p)) = _
  simp [turnFieldIndex, turnFieldEquiv]

private theorem turnAlgebra_basis {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ)
    (S : Finset (Fin (4*m))) :
    ∃ c : ℂ, turnAlgebra E phase (basis m S) = c • basis m (S.map (turnFieldIndex E).toEmbedding) := by
  let T := S.map (turnFieldIndex E).toEmbedding
  have hT : T.card = S.card := Finset.card_map _
  let t := T.orderIsoOfFin hT
  let q : Fin S.card → Fin (4*m) := fun i => turnFieldIndex E (S.orderEmbOfFin rfl i)
  have hq : ∀ i, q i ∈ T := fun i =>
    Finset.mem_map.mpr ⟨_, S.orderEmbOfFin_mem rfl i, rfl⟩
  let f : Fin S.card → Fin S.card := fun i => t.symm ⟨q i,hq i⟩
  have hf : Function.Injective f := fun i j h =>
    (S.orderEmbOfFin rfl).injective ((turnFieldIndex E).injective
      (congrArg Subtype.val (t.symm.injective h)))
  let π : Equiv.Perm (Fin S.card) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  let c (i : Fin (4*m)) : ℂ :=
    if ((turnFieldEquiv m).symm i).2.2 then phase ((turnFieldEquiv m).symm i).2.1 else 1
  have hmap (i : Fin (4*m)) :
      o4TurnGenerators E phase (Pi.single i 1) = c i • Pi.single (turnFieldIndex E i) 1 := by
    obtain ⟨x,rfl⟩ := (turnFieldEquiv m).surjective i
    rcases x with ⟨b,a,p⟩
    have hi : turnFieldIndex E (turnFieldEquiv m (b,a,p)) = turnFieldSlot (b,E a,p) :=
      turnFieldIndex_slot E b a p
    rw [hi]
    simp only [c, Equiv.symm_apply_apply]
    change o4TurnGenerators E phase (Pi.single (turnFieldSlot (b,a,p)) 1) = _
    cases b <;> simp only [turnFieldSlot, Bool.false_eq_true, ite_false, ite_true,
      turnGenerators_phi, turnGenerators_xi]
  have hqπ (i : Fin S.card) : q i = T.orderEmbOfFin hT (π i) := by
    change q i = (t (t.symm ⟨q i,hq i⟩)).val
    rw [OrderIso.apply_symm_apply]
  refine ⟨(∏ i : Fin S.card, c (S.orderEmbOfFin rfl i)) * ((π.sign : ℤ) : ℂ), ?_⟩
  unfold turnAlgebra
  rw [map_basis_eq_ιMulti]
  simp only [hmap, AlternatingMap.map_smul_univ]
  have he : (fun i => (Pi.single (q i) 1 : Gen m)) =
      (fun i => (Pi.single (T.orderEmbOfFin hT i) 1 : Gen m)) ∘ π := by
    funext i
    rw [Function.comp_apply, hqπ]
  change (_ : ℂ) • ExteriorAlgebra.ιMulti ℂ S.card (fun i => Pi.single (q i) 1) = _
  rw [he, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
    ← basis_eq_ιMulti hT (T.orderEmbOfFin hT).strictMono (fun i => T.orderEmbOfFin_mem hT i),
    smul_smul]

/-- The actual quarter-turn fixes the vacuum coefficient. -/
theorem o4ExteriorQuarterTurn_scalarPart (b L : ℝ) (hb : 0 < b) (hL : 0 < L)
    (X : Alg (irDim b L)) :
    scalarPart (o4ExteriorQuarterTurn b L hb hL X) = scalarPart X := by
  let e := o4ModeQuarterTurn b L hb hL
  let p := fun a => o4TurnPhase ((irEquiv b L).symm a).2
  change scalarPart (turnAlgebra e p X) = scalarPart X
  change (scalarPart.comp (turnAlgebra e p).toLinearMap) X = scalarPart X
  apply LinearMap.congr_fun
  apply (basis (irDim b L)).ext
  intro S
  by_cases hs : S = ∅
  · subst S
    rw [basis_empty]
    simp
  · obtain ⟨a,ha⟩ := turnAlgebra_basis e p S
    simp [ha, hs, scalarPart, Module.Basis.coord_apply]

/-- Scalar field renormalization by exterior degree commutes with the
finite quarter-turn. -/
theorem o4ExteriorQuarterTurn_rescaleEven (b L : ℝ) (hb : 0 < b) (hL : 0 < L)
    (c : ℂ) (X : Alg (irDim b L)) :
    o4ExteriorQuarterTurn b L hb hL (rescaleEven c X) =
      rescaleEven c (o4ExteriorQuarterTurn b L hb hL X) := by
  let e := o4ModeQuarterTurn b L hb hL
  let p := fun a => o4TurnPhase ((irEquiv b L).symm a).2
  change ((turnAlgebra e p).toLinearMap.comp (rescaleEven c)) X =
    ((rescaleEven c).comp (turnAlgebra e p).toLinearMap) X
  apply LinearMap.congr_fun
  apply (basis (irDim b L)).ext
  intro S
  obtain ⟨a,ha⟩ := turnAlgebra_basis e p S
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, rescaleEven, Module.Basis.constr_basis,
    map_smul, ha, Finset.card_map]
  rw [smul_comm]

private noncomputable def orderedSign {m : ℕ} (i j : Fin (4*m)) : ℂ := if i < j then 1 else -1

private theorem orderedSign_sq {m : ℕ} (i j : Fin (4*m)) : orderedSign i j ^ 2 = 1 := by
  by_cases h : i < j <;> simp [orderedSign, h]

private theorem basis_pair_ordered {m : ℕ} {i j : Fin (4*m)} (h : i ≠ j) :
    basis m {i,j} = orderedSign i j • (gen i * gen j) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [basis_pair hlt, orderedSign, ite_eq_left hlt, one_smul]
  · rw [Finset.pair_comm, basis_pair hgt, orderedSign, ite_eq_right (not_lt_of_gt hgt),
      neg_one_smul, gen_anticomm i j, neg_neg]

private theorem turn_ordered_coord {m : ℕ} (E : Equiv.Perm (Fin m)) (phase : Fin m → ℂ)
    (a d : Fin m) (X : Alg m) :
    let i := phiIdx a true
    let j := phiIdx d false
    let i' := phiIdx (E a) true
    let j' := phiIdx (E d) false
    orderedSign i' j' * (basis m).coord {i',j'} (turnAlgebra E phase X) =
      phase a * (orderedSign i j * (basis m).coord {i,j} X) := by
  classical
  intro i j i' j'
  let S : Finset (Fin (4*m)) := {i,j}
  let T : Finset (Fin (4*m)) := {i',j'}
  have hm : S.map (turnFieldIndex E).toEmbedding = T := by
    simp only [S, T, Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]
    change {turnFieldIndex E (turnFieldSlot (false,a,true)),
      turnFieldIndex E (turnFieldSlot (false,d,false))} = _
    rw [turnFieldIndex_slot, turnFieldIndex_slot]
    rfl
  have hg (p : Bool) (k : Fin m) : turnAlgebra E phase (gen (phiIdx k p)) =
      (if p then phase k else 1) • gen (phiIdx (E k) p) := by
    simp only [turnAlgebra, gen, ExteriorAlgebra.map_apply_ι, turnGenerators_phi, map_smul]
  have hs : i ≠ j := fun h => by simp only [i, j, phiIdx_inj, Bool.true_eq_false, and_false] at h
  have ht : i' ≠ j' := fun h => by simp only [i', j', phiIdx_inj, Bool.true_eq_false, and_false] at h
  let R := (orderedSign i j) • (basis m).coord S
  let R' := (orderedSign i' j') • (basis m).coord T
  have he : R'.comp (turnAlgebra E phase).toLinearMap = phase a • R := by
    apply (basis m).ext
    intro U
    by_cases hU : U = S
    · subst U
      have hp : gen i' * gen j' = orderedSign i' j' • basis m T := by
        rw [basis_pair_ordered ht, smul_smul, ← pow_two, orderedSign_sq, one_smul]
      have hImg : turnAlgebra E phase (basis m S) =
          (orderedSign i j * phase a * orderedSign i' j') • basis m T := by
        rw [basis_pair_ordered hs, map_smul, map_mul, hg true a, hg false d]
        simp only [Bool.false_eq_true, ite_true, ite_false, one_smul, smul_mul_assoc,
          show gen (phiIdx (E a) true) * gen (phiIdx (E d) false) = _ from hp, smul_smul, mul_assoc]
      simp only [R, R', LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
        hImg, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
      linear_combination (orderedSign i j * phase a) * orderedSign_sq i' j'
    · obtain ⟨c,hc⟩ := turnAlgebra_basis E phase U
      have hdiff : U.map (turnFieldIndex E).toEmbedding ≠ T :=
        fun h => hU (Finset.map_injective _ (h.trans hm.symm))
      simp [R, R', hc, Ne.symm hdiff, Ne.symm hU, Module.Basis.coord_apply]
  exact LinearMap.congr_fun he X

/-- Rotation of the signed readout at both external mode indices,
including the sign of the ordered plus-minus pair. -/
theorem o4BilinearModeReadout_quarterTurn (b L : ℝ) (hb : 0 < b) (hL : 0 < L)
    (X : Alg (irDim b L)) (n : ℤ × ℤ) (a : O4SourceLabel) :
    o4BilinearModeReadout b L (o4ExteriorQuarterTurn b L hb hL X)
        (referenceDensityQuarterTurn n) a =
      o4TurnPhase a.1 * o4BilinearModeReadout b L X n a := by
  classical
  unfold o4BilinearModeReadout
  by_cases hn : n ∈ irModes b L
  · have hr := (o4QuarterTurn_mem_irModes hb hL n).mpr hn
    rw [dite_eq_left hr, dite_eq_left hn]
    let E := o4ModeQuarterTurn b L hb hL
    let p := fun i => o4TurnPhase ((irEquiv b L).symm i).2
    let u (w : ℤˣ) := irEquiv b L (⟨n, hn⟩, w)
    let v (w : ℤˣ) := irEquiv b L (⟨referenceDensityQuarterTurn n, hr⟩, w)
    have hu (w : ℤˣ) : E (u w) = v w := by
      apply (irEquiv b L).symm.injective
      simp only [E, u, v, o4ModeQuarterTurn_decode, Equiv.symm_apply_apply]
    have hp : p (u a.1) = o4TurnPhase a.1 := by simp only [p, u, Equiv.symm_apply_apply]
    have hh := turn_ordered_coord E p (u a.1) (u a.2) X
    dsimp only at hh
    rw [hu, hu, hp] at hh
    change ((L : ℂ)^2 * orderedSign (phiIdx (v a.1) true) (phiIdx (v a.2) false)) *
        (basis _).coord {phiIdx (v a.1) true, phiIdx (v a.2) false} (turnAlgebra E p X) =
      o4TurnPhase a.1 * (((L : ℂ)^2 * orderedSign (phiIdx (u a.1) true) (phiIdx (u a.2) false)) *
        (basis _).coord {phiIdx (u a.1) true, phiIdx (u a.2) false} X)
    rw [mul_assoc, hh]
    ring
  · have hr : referenceDensityQuarterTurn n ∉ irModes b L :=
      fun h => hn ((o4QuarterTurn_mem_irModes hb hL n).mp h)
    rw [dite_eq_right hr, dite_eq_right hn, mul_zero]

end TiltedIsing.Impl.RG
