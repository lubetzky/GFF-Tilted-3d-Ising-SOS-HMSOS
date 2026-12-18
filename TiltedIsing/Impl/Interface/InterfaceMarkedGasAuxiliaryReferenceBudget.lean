-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReferenceGroups
import TiltedIsing.Impl.Interface.InterfaceMarkedGasExp

/-! # Local absolute bound for reference marks on auxiliary cylinders -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- A reference incidence belongs to the tiling closure of its label. The connected
lift covers the incidence plaquette, and projection removes the period between lifts. -/
theorem auxiliaryReferenceMark_site_mem_footprint (m : AuxiliaryReferenceMark U s) :
    m.2.1 ∈ auxiliaryReferenceMarkFootprint U s m := by
  let S := U.sectorEquiv s
  let p := m.2.1
  let N := (U.family.carrier (some s) m.1).map (U.auxiliaryPlaquetteEquiv s).toEmbedding
  have hp := Finset.mem_inter.mp m.2.2
  have hconn : ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)).Connected := by
    let f : ((U.family.graph (some s)).induce
        (U.family.carrier (some s) m.1 : Set _)) →g
        ((interfaceCylinderPlaquetteGraph S).induce (N : Set _)) :=
      { toFun := fun q => ⟨U.auxiliaryPlaquetteEquiv s q.1,
          Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
        map_rel' := fun {q r} h => (U.auxiliaryGraph_matches s q.1 r.1).mp h }
    apply (U.family.carrier_connected (some s) m.1).map f
    intro q
    obtain ⟨r, hr, hq⟩ := Finset.mem_map.mp q.2
    exact ⟨⟨r, hr⟩, Subtype.ext hq⟩
  let b₀ := InterfaceCylinderPlaquette.liftOne S (U.auxiliaryPlaquetteEquiv s p)
  have hsite (root : InterfaceCylinderLiftRoot S N) :
      ∃ q ∈ projectedPlaquetteTriangles b₀, ∃ v ∈ interfaceConnectedCarrierProjection S N root,
        ∃ d : diagonalLattice S.n S.Θ₁ S.Θ₂, translateHex d.val q = v := by
    have hpN : U.auxiliaryPlaquetteEquiv s p ∈ N := Finset.mem_map.mpr ⟨p, hp.2, rfl⟩
    obtain ⟨b, hb, hproj⟩ :=
      interfaceConnectedCarrierLift_projects_onto S N hconn root hpN
    rw [← interfaceCylinderPlaquetteProjection_liftOne S (U.auxiliaryPlaquetteEquiv s p)] at hproj
    let a := b.1 - b₀.1
    have ha : a ∈ S.periodLattice :=
      QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.snd hproj)
    have hb₀ : interfaceTranslateBond a b₀ = b := by
      apply Prod.ext
      · change b₀.1 + (b.1 - b₀.1) = b.1
        abel
      · exact (congrArg Prod.fst hproj).symm
    have hdiag : diagProj a ∈ diagonalLattice S.n S.Θ₁ S.Θ₂ := by
      rw [InterfaceMatchingSector.periodLattice_eq_periodHom_range] at ha
      obtain ⟨d, e⟩ := ha
      change diagonalProjection a ∈ _
      rw [← e, matchingPeriodHom_projection]
      exact d.2
    let q := (plaquetteEdge b₀.1 b₀.2).1
    have hq : q ∈ projectedPlaquetteTriangles b₀ := by
      simp [q, projectedPlaquetteTriangles]
    refine ⟨q, hq, translateHex (diagProj a) q, ⟨b, hb, ?_⟩, ⟨diagProj a, hdiag⟩, rfl⟩
    change translateHex (diagProj a) q ∈ (projectedPlaquetteTriangles b : Set HexVertex)
    rw [← hb₀, projectedPlaquetteTriangles_translateBond]
    exact ⟨q, hq, rfl⟩
  have hmeet : interfacePlaquetteMeetsProjectedCarrier U (some s) p m.1 := by
    unfold interfacePlaquetteMeetsProjectedCarrier InterfacePerturbation.projectedCarrier
      InterfacePerturbation.projectedPlaquetteTriangles interfaceProjectedCarrierOf
    exact hsite _
  exact Finset.mem_image.mpr ⟨⟨p, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmeet⟩, rfl⟩

/-- The total absolute weight of the reference marks retained by a finite face window is
charged to that window. This applies in every matching sector (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryReferenceMark_local_abs_le (t : ℝ) (ht : U.threshold ≤ t)
    (W : Finset (U.family.Plaquette (some s))) :
    (∑' m : AuxiliaryReferenceMark U s, if auxiliaryReferenceMarkFootprint U s m ⊆ W
      then ENNReal.ofReal |auxiliaryReferenceMarkWeight U s t m| else 0) ≤
      ENNReal.ofReal ((W.card : ℝ) * (U.normC * Real.exp (-U.normc * t))) := by
  let F := U.family
  let f := restrictedContactTerm F t (some s) (fun _ => True) W
  have hv := interfaceContactVariation F U.normC U.normc U.threshold
    U.normC_pos U.normc_pos U.threshold_pos U.contactNormBound t ht (some s)
    (fun _ => True) (fun _ => True) W W
  rw [ENNReal.tsum_sigma' (fun m : AuxiliaryReferenceMark U s =>
    if auxiliaryReferenceMarkFootprint U s m ⊆ W then
      ENNReal.ofReal |auxiliaryReferenceMarkWeight U s t m| else 0)]
  calc
    _ ≤ ∑' x, ENNReal.ofReal |f x| := by
      apply ENNReal.tsum_le_tsum
      intro x
      let A := auxiliaryReferenceMarkSites U s x
      by_cases hc : ∃ p, p ∈ W ∧ p ∈ F.carrier (some s) x
      · have hfx : f x = contactActivity F t (some s) x := by
          unfold f restrictedContactTerm
          rw [ite_eq_left trivial]
          unfold contactIndicator
          split_ifs with h
          · exact mul_one _
          · exact (h hc).elim
        trans ∑' _ : {p // p ∈ A}, ENNReal.ofReal
          |contactActivity F t (some s) x / (A.card : ℝ)|
        · apply ENNReal.tsum_le_tsum
          intro p
          split_ifs <;> simp [auxiliaryReferenceMarkWeight, A, F]
        · by_cases hA : A.Nonempty
          · have hpos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
            rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
              Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              abs_div, abs_of_pos hpos, hfx]
            apply le_of_eq
            congr 1
            field_simp
          · have hA' : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
            simp [hA']
      · have hzero (p : {p // p ∈ A}) :
            ¬ auxiliaryReferenceMarkFootprint U s ⟨x, p⟩ ⊆ W := by
          intro hf
          exact hc ⟨p.1, hf (auxiliaryReferenceMark_site_mem_footprint U s ⟨x, p⟩),
            (Finset.mem_inter.mp p.2).2⟩
        simp [hzero]
    _ ≤ _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => abs_nonneg (f x)) hv.2.2.2.2.2.1.abs]
      exact ENNReal.ofReal_le_ofReal hv.2.1

/-- The absolute budget on the matching cylinder in the `N₃ = 0` branch
(Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). The window may be any finite set of plaquettes. -/
theorem auxiliaryReferenceConfig_local_abs_le (t : ℝ) (ht : U.threshold ≤ t)
    (W : Finset (U.family.Plaquette (some s))) :
    (∑' c : AuxiliaryReferenceMark U s →₀ ℕ,
      if ∀ m ∈ c.support, auxiliaryReferenceMarkFootprint U s m ⊆ W
      then ENNReal.ofReal |auxiliaryReferenceConfigWeight U s t c| else 0) ≤
      ENNReal.ofReal (Real.exp ((W.card : ℝ) * (U.normC * Real.exp (-U.normc * t)))) := by
  let a : AuxiliaryReferenceMark U s → ℝ := fun m =>
    if auxiliaryReferenceMarkFootprint U s m ⊆ W then |auxiliaryReferenceMarkWeight U s t m| else 0
  have ha (m : AuxiliaryReferenceMark U s) : 0 ≤ a m := by
    simp only [a]
    split_ifs <;> positivity
  have hlocal := auxiliaryReferenceMark_local_abs_le U s t ht W
  have hsum : ∑' m, ENNReal.ofReal (a m) ≤
      ENNReal.ofReal ((W.card : ℝ) * (U.normC * Real.exp (-U.normc * t))) := by
    convert hlocal using 1
    apply tsum_congr
    intro m
    simp only [a]
    split_ifs <;> simp
  have hs : Summable a := by
    have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum
    simpa only [ENNReal.toReal_ofReal (ha _)] using ENNReal.summable_toReal hfinite
  have hreal : ∑' m, a m ≤ (W.card : ℝ) * (U.normC * Real.exp (-U.normc * t)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha hs] at hsum
    have hnonneg : 0 ≤ (W.card : ℝ) * (U.normC * Real.exp (-U.normc * t)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg U.normC_pos.le (Real.exp_nonneg _))
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hsum
  have hterm (c : AuxiliaryReferenceMark U s →₀ ℕ) :
      (if ∀ m ∈ c.support, auxiliaryReferenceMarkFootprint U s m ⊆ W
        then ENNReal.ofReal |auxiliaryReferenceConfigWeight U s t c| else 0) ≤
      ∏ m ∈ c.support, ENNReal.ofReal (a m ^ c m / ((c m).factorial : ℝ)) := by
    by_cases hW : ∀ m ∈ c.support, auxiliaryReferenceMarkFootprint U s m ⊆ W
    · rw [ite_eq_left hW, auxiliaryReferenceConfigWeight, Finsupp.prod, Finset.abs_prod,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro m hm
      simp [a, hW m hm, abs_div, abs_pow]
    · rw [ite_eq_right hW]
      exact bot_le
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  refine (MarkedGas.tsum_config_le_exp a ha hs).trans ?_
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hreal)

end
end TiltedIsing.Impl.Interface

/-!
## `auxiliaryReferenceConfig_local_abs_le`

```lean
theorem auxiliaryReferenceConfig_local_abs_le {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ) (ht : U.threshold ≤ t)
    (W : Finset (U.family.Plaquette (some s))) :
    (∑' c : AuxiliaryReferenceMark U s →₀ ℕ,
      if ∀ m ∈ c.support, auxiliaryReferenceMarkFootprint U s m ⊆ W
      then ENNReal.ofReal |auxiliaryReferenceConfigWeight U s t c| else 0) ≤
      ENNReal.ofReal (Real.exp ((W.card : ℝ) * (U.normC * Real.exp (-U.normc * t))))
```

* Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`], reference-mark bound. The window `W` is any finite set on the
  matching's own cylinder. The support test retains precisely the configurations
  whose constituent reference-mark footprints lie in that window.
* The activity of a retained configuration includes the factorial for each
  multiplicity. The exponent is the window size times the contact norm rate.
  For `N₃ = 0` all objects are reference marks, so the inequality applies
  to the full marked sum in that branch.
-/
