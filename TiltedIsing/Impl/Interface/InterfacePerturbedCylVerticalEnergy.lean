-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylVerticalGas
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
public import TiltedIsing.Impl.Tetris.QuotientOneStepNode

/-! # Additivity of the excess of a separated vertical family over `P`

The energy drop of the patch of a separated family of vertical defects over `R` is the sum of the
drops of its defects (§3.3.2 [`sec:interface-first-fiber`]; the proof of Lemma 3.24 [`lem:interface-components`], over `Γ_M` by
the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]); the proof applies the generic `quotientOneStep_node` injectivity clause in the
transverse quotient `cylQuotient P`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {hinj : CylNoVerticalPeriod P}
  {hfin : CylFiniteIndex P} {R : Cube → Bool}

/-- A configuration periodic under the quotient physical periods is `P`-periodic. -/
theorem cylPeriodic_of_quotientPeriodic {σ : Cube → Bool}
    (h : IsQuotientPeriodicConfig (cylQuotient P hinj hfin) σ) : CylPeriodic P σ := by
  intro t c
  let p : (cylQuotient P hinj hfin).periods := ⟨axisProjection 2 (P t), ⟨t, rfl⟩⟩
  have hp := Classical.choose_spec p.2
  have h0 : axisProjection 2 (P (Classical.choose p.2 - t)) = 0 := by
    rw [map_sub, map_sub]
    have : axisProjection 2 (P (Classical.choose p.2)) = axisProjection 2 (P t) := hp
    rw [this, sub_self]
  have hz := hinj _ h0
  have heq : P (Classical.choose p.2) = P t := by
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have := h p c
  rw [quotientTranslateCube_cyl hinj hfin, heq] at this
  exact this

theorem cylDefect_planeDiffSupport (hanti : AntitoneIn 2 R) (hends : HasVerticalEnds R)
    (d : CylAxisDefect P 2 R) :
    PlaneDiffSupport d.configuration (cylHeight R) = cylAxisSupportLift P 2 d.support := by
  rw [← d.supportLiftEq]
  ext x
  simp only [PlaneDiffSupport, axisDefectSupport, Set.mem_setOf_eq]
  rw [sosSpin_cylHeight hanti hends]
  rfl

theorem cylDefectFiber_excessNat (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (hanti : AntitoneIn 2 R) (d : CylAxisDefect P 2 R) (hne : d.support.Nonempty) :
    (quotientPreimageExcessOn (cylQuotient P hinj hfin) d.configuration
      (d.support : Set (TransverseQuotientSites (cylQuotient P hinj hfin))) : ℝ) =
      (cylEnergy P d.configuration : ℝ) - cylEnergy P R := by
  have := cylDefectFiber_excess (hinj := hinj) (hfin := hfin) hper hends hanti d hne
  rw [← this]
  unfold quotientFiberExcess
  rw [cylDefectFiber_support hper hends hanti d]
  rfl

theorem cylDefectFiber_excessNat_pos (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (hanti : AntitoneIn 2 R) (d : CylAxisDefect P 2 R) (hne : d.support.Nonempty) :
    0 < quotientPreimageExcessOn (cylQuotient P hinj hfin) d.configuration
      (d.support : Set (TransverseQuotientSites (cylQuotient P hinj hfin))) := by
  set s := cylDefectFiber P (hinj := hinj) (hfin := hfin) hper hends d with hs
  have h2 := quotientFiberExcess_ge_two_card (cylQuotient P hinj hfin)
    (cylQuotientHeight hinj hfin hper hends) s
  have hsupp := cylDefectFiber_support (hinj := hinj) (hfin := hfin) hper hends hanti d
  have hcard : 0 < (quotientFiberDefectSupportFinset (cylQuotient P hinj hfin)
      (cylQuotientHeight hinj hfin hper hends) s).card := by
    apply Finset.card_pos.mpr
    obtain ⟨v, hv⟩ := hne
    refine ⟨v, ?_⟩
    have h' : v ∈ (quotientFiberDefectSupportFinset (cylQuotient P hinj hfin)
        (cylQuotientHeight hinj hfin hper hends) s :
          Set (TransverseQuotientSites (cylQuotient P hinj hfin))) := by
      rw [quotientFiberDefectSupportFinset_coe_eq, hsupp]; exact hv
    exact Finset.mem_coe.mp h'
  have hq : quotientFiberExcess (cylQuotient P hinj hfin) (cylQuotientHeight hinj hfin hper hends)
      s = quotientPreimageExcessOn (cylQuotient P hinj hfin) d.configuration
        (d.support : Set _) := by
    unfold quotientFiberExcess
    rw [hsupp]
    rfl
  omega

/-- The excess of a separated family of vertical defects is the sum of the excesses. -/
theorem cylVerticalFamily_energy (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    (hper : CylPeriodic P R) (hends : HasVerticalEnds R)
    (hanti : AntitoneIn 2 R) (F : Finset (CylAxisDefect P 2 R))
    (hne : ∀ d ∈ F, d.support.Nonempty) (hsep : CylAxisDefectFamilySeparated F) :
    (cylEnergy P (combineCylAxisDefectFamily P 2 R F hsep) : ℝ) - cylEnergy P R =
      ∑ d ∈ F, ((cylEnergy P d.configuration : ℝ) - cylEnergy P R) := by
  let Q := cylQuotient P hinj hfin
  let h := cylQuotientHeight hinj hfin hper hends
  have hG : sosSpin h.1 = R := sosSpin_cylHeight hanti hends
  by_cases hF0 : F = ∅
  · subst hF0
    have : combineCylAxisDefectFamily P 2 R ∅ hsep = R := by
      funext c; simp [combineCylAxisDefectFamily]
    simp [this]
  let e : Fin F.card ≃ ↥F :=
    (finCongr (Fintype.card_coe F).symm).trans (Fintype.equivFin ↥F).symm
  let D : Fin F.card → Set (TransverseQuotientSites Q) := fun i => (e i).1.support
  let I : Fin F.card → Cube → Bool := fun i => (e i).1.configuration
  have hmodI : ∀ i, IsQuotientModification Q (I i) h (D i) := by
    intro i
    exact ⟨(cylDefectFiber P (hinj := hinj) (hfin := hfin) hper hends (e i).1).2.1,
      (cylDefectFiber P (hinj := hinj) (hfin := hfin) hper hends (e i).1).2.2.1,
      (cylDefectFiber P (hinj := hinj) (hfin := hfin) hper hends (e i).1).2.2.2,
      cylDefect_planeDiffSupport hanti hends (e i).1⟩
  have hsepQ : QuotientPairwiseSeparatedSupports Q D := by
    intro i j hij x hx y hy hadj
    have hne' : (e i).1 ≠ (e j).1 := fun heq => hij (e.injective (Subtype.ext heq))
    rcases hadj with hxy | hxy
    · exact hsep _ (e i).2 _ (e j).2 hne' x hx y hy (Or.inl hxy)
    · exact hsep _ (e i).2 _ (e j).2 hne' x hx y hy (Or.inr hxy)
  have hconn : ∀ i, ((quotientSupportGraph Q).induce (D i)).Connected := fun i =>
    cylSupport_connected (hinj := hinj) (hfin := hfin) (e i).1.support (hne _ (e i).2)
      (e i).1.connected
  obtain ⟨-, hplain, -⟩ := quotientOneStep_node.1 Q h D hconn hsepQ
  obtain ⟨hmodc, hexc⟩ := hplain I hmodI
  have hcomb : combineQuotientPatches Q h D I = combineCylAxisDefectFamily P 2 R F hsep := by
    funext c
    have hmemiff : (∃ i, QuotientAddGroup.mk (squareOfCube c) ∈ D i) ↔
        ∃ d ∈ F, axisPlanePoint 2 c ∈ cylAxisSupportLift P 2 d.support := by
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨(e i).1, (e i).2, hi⟩
      · rintro ⟨d, hd, hc⟩
        exact ⟨e.symm ⟨d, hd⟩, by
          show QuotientAddGroup.mk (squareOfCube c) ∈ (e (e.symm ⟨d, hd⟩)).1.support
          rw [Equiv.apply_symm_apply]; exact hc⟩
    unfold combineQuotientPatches
    by_cases hx : ∃ i, QuotientAddGroup.mk (squareOfCube c) ∈ D i
    · rw [dif_pos hx]
      have hi := Classical.choose_spec hx
      rw [combineCylAxisDefectFamily_eq_on_support F hsep (e (Classical.choose hx)).1
        (e (Classical.choose hx)).2 c hi]
    · rw [dif_neg hx, hG]
      rw [combineCylAxisDefectFamily_eq_off_support F hsep c]
      · intro d hd hc
        exact hx (hmemiff.mpr ⟨d, hd, hc⟩)
  rw [hcomb] at hmodc hexc
  have hperc : CylPeriodic P (combineCylAxisDefectFamily P 2 R F hsep) :=
    cylPeriodic_of_quotientPeriodic hmodc.1
  have hendsc : HasVerticalEnds (combineCylAxisDefectFamily P 2 R F hsep) := hmodc.2.1.1
  have hid := quotientPreimageExcessOn_eq_quotientIsingEnergy_sub Q h _ _ hmodc
  have hEc : cylEnergy P (combineCylAxisDefectFamily P 2 R F hsep) =
      quotientIsingEnergy Q (combineCylAxisDefectFamily P 2 R F hsep) :=
    cylEnergy_eq_quotientIsingEnergy hinj hfin hperc hendsc
  have hER : cylEnergy P R = quotientIsingEnergy Q R :=
    cylEnergy_eq_quotientIsingEnergy hinj hfin hper hends
  rw [hG] at hid
  rw [← hEc, ← hER] at hid
  -- each summand
  have hterm : ∀ i, (quotientPreimageExcessOn Q (I i) (D i) : ℝ) =
      (cylEnergy P (e i).1.configuration : ℝ) - cylEnergy P R := fun i =>
    cylDefectFiber_excessNat hper hends hanti (e i).1 (hne _ (e i).2)
  have hpos : 0 < quotientPreimageExcessOn Q
      (combineCylAxisDefectFamily P 2 R F hsep) (⋃ i, D i) := by
    rw [hexc]
    have hFne : 0 < F.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF0)
    refine lt_of_lt_of_le (cylDefectFiber_excessNat_pos (hinj := hinj) (hfin := hfin) hper hends
      hanti (e (⟨0, hFne⟩ : Fin F.card)).1 (hne _ (e (⟨0, hFne⟩ : Fin F.card)).2)) ?_
    exact Finset.single_le_sum (f := fun i => quotientPreimageExcessOn Q (I i) (D i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hFne⟩ : Fin F.card))
  have hlt : cylEnergy P R < cylEnergy P (combineCylAxisDefectFamily P 2 R F hsep) := by
    by_contra hge
    have : cylEnergy P (combineCylAxisDefectFamily P 2 R F hsep) - cylEnergy P R = 0 :=
      Nat.sub_eq_zero_of_le (not_lt.mp hge)
    omega
  have hreal : (cylEnergy P (combineCylAxisDefectFamily P 2 R F hsep) : ℝ) - cylEnergy P R =
      (quotientPreimageExcessOn Q (combineCylAxisDefectFamily P 2 R F hsep) (⋃ i, D i) : ℝ) := by
    rw [hid, Nat.cast_sub hlt.le]
  rw [hreal, hexc]
  push_cast
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  have := Equiv.sum_comp e (fun d : ↥F => (cylEnergy P d.1.configuration : ℝ) - cylEnergy P R)
  rw [this]
  exact Finset.sum_coe_sort F (fun d => (cylEnergy P d.configuration : ℝ) - cylEnergy P R)

end
end TiltedIsing.Impl.Interface
end
