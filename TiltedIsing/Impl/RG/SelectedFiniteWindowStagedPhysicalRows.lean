-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPhysicalTransfer
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAt
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedAtomicFibre
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneMass

/-! # Physical prepared rows from the stopped winding trajectory -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Every relevant word of the signed torus step groups only restored atoms.
This holds also at the physical evaluation period. -/
theorem StagedOrdinaryAuxiliaryStep.relevant_eq_atom
    {w : Window} {g S : ℝ} {hS : 0 < S} {j : ℕ}
    {u v : ∀ q : SectorWord 0, VM q.1 0}
    (hStep : StagedOrdinaryAuxiliaryStep w g S hS j u v)
    (q : SectorWord 0) (hq : ¬ 3 ≤ q.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1)) :
    v q = VectorMeasure.dirac 0 (v q univ) := by
  refine finiteWindowPreparedFibre_eq_atom_of_atomicRows _ (v q) ?_ (hStep q)
  rintro ⟨b,hb⟩
  cases b with
  | inr lab =>
      obtain rfl : _ = q := hb
      exact ⟨_,rfl⟩
  | inl b =>
      exfalso
      apply hq
      rw [← hb]
      exact finiteWindowReceivingBranch_label_irrelevant _ (fun _ => selectedPlaneDirections_length_le_two _) b.2 _

/-- Project the unmasked transfer on the same physical rows. The finite
plane budget and pointwise winding defect bound their two receiving sectors. -/
theorem rowsAt_physical_of_stagedFullTransfer_and_winding
    (w : Window) (g κ κ' ρ A E : ℝ) (hκ : 0 ≤ κ) (hκ' : κ ≤ κ')
    (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0)
    (hPlane : StagedOrdinaryPlaneBudget w g κ' ρ A v)
    (hDef : ∀ j < jointStop w, stagedOrdinaryInputDefect w κ ρ u v j ≤ ENNReal.ofReal (E*|g|))
    (hStep : ∀ j, j+1 < jointStop w → StagedOrdinaryAuxiliaryStep w g w.L w.pos j (u j) (u (j+1)))
    (hFull : StagedOrdinaryFullTransfer w g u) (j : ℕ) (hj : j+1 < jointStop w) :
    let t := ENNReal.ofReal (A*|g|) + ENNReal.ofReal (E*|g|)
    RowsAt w g κ ρ (j+1) w.L w.pos t t (u (j+1)) := by
  classical
  intro t
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  let R := stagedScale (j+1)
  let f (q : SectorWord 0) := q.1
  let d (q : SectorWord 0) := selectedPlaneDirections ∘ q.2.1
  let irr (q : SectorWord 0) := 3 ≤ q.1/2 + ordinaryJetOrder (d q)
  let mass := nativeJetFamilyMassAt (m := 0) f T κ ρ R R d
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos _) Fact.out⟩
  obtain ⟨hZero,hBound⟩ := hPlane (j+1) hj
  have hPlaneT : nativeJetFamilyMass (m := 0) f T κ ρ R R d (v (j+1)) ≤ ENNReal.ofReal (A*|g|) :=
    (ordinaryPlaneTorusMass_le T κ κ' ρ (j+1) hκ hκ' (v (j+1)) hZero).trans hBound
  have hMass : mass (u (j+1)) ≤ t := by
    have hT : 0 < R*T := Fact.out
    simp only [mass,nativeJetFamilyMassAt,dite_eq_left hT]
    have h := nativeJetFamilyMass_sub_le (m := 0) f T κ ρ R R d (u (j+1)) (v (j+1)) 0
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, ← Pi.sub_def] at h
    exact h.trans ((add_le_add (hDef (j+1) hj) hPlaneT).trans_eq (add_comm _ _))
  have hRestrict (P : SectorWord 0 → Prop) [DecidablePred P] :
      mass (fun q => if P q then u (j+1) q else 0) ≤ mass (u (j+1)) := by
    have hT : 0 < R*T := Fact.out
    simp only [mass,nativeJetFamilyMassAt,dite_eq_left hT]
    apply ENNReal.tsum_le_tsum
    intro q
    by_cases hq : P q
    · simp [hq]
    · simp [hq,nativeJetMass]
  have hIrr := (hRestrict irr).trans hMass
  have hLoc : mass (fun q => if irr q then 0 else u (j+1) q) ≤ t := by
    simpa only [ite_not] using (hRestrict fun q => ¬ irr q).trans hMass
  refine ⟨hMass.trans le_self_add,hIrr,hLoc,(hStep j hj).relevant_eq_atom,?_⟩
  intro k
  obtain ⟨μ,_,hMask⟩ := coord_receivingProjection c w.L (j+1) k
  change ∀ V, (basis _).coord k (nativeReceivingLowModeProjection c w.L (j+1) V) =
    μ * (basis _).coord k V at hMask
  let X := gmt20NativeShellInput (packet7C3Parameters w.D) c w.L
    (zAt w g (j+1)) (ordinary w g (j+1) w.L)
  let W (p : SelectedScalarInputWord) := finiteWindowTransferWord w
    (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2) Fin.elim0 (u (j+1) ⟨p.1.val,p.2,Fin.elim0⟩)
  let Q := nativeReceivingLowModeProjection c w.L (j+1)
  change HasSum (fun p => (basis _).coord k (Q (W p))) ((basis _).coord k (Q X))
  simp only [Q,hMask]
  exact ((hFull (j+1) hj).2 k).mul_left μ

private theorem stagedRows_torusWeight_mono
    {I : Type*} [Fintype I] (T : ℝ) [Fact (0 < T)] {κ κ' : ℝ} (hκ : κ ≤ κ')
    (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight T κ x ≤ referenceUV_torusSteinerWeight T κ' x := by
  classical
  cases isEmpty_or_nonempty I
  · simp [referenceUV_torusSteinerWeight, referenceUV_steinerTupleWeight,
      referenceUV_steinerWeight, steinerLength_empty_eq_zero]
  · exact referenceTorus_torusSteinerWeight_mono T hκ x

/-- Lowering the spatial exponent preserves every signed row and lowers
the total, irrelevant and relevant mass bounds. -/
theorem rowsAt_mono_spatial
    (w : Window) (g κ κ' ρ S : ℝ) (hS : 0 < S) (j : ℕ) (hκ : κ ≤ κ')
    {B A : ℝ≥0∞} (v : ∀ q : SectorWord 0, VM q.1 0)
    (h : RowsAt w g κ' ρ j S hS B A v) : RowsAt w g κ ρ j S hS B A v := by
  let T := packet7InitialRadius w.D/2*S
  let R := stagedScale j
  let d (q : SectorWord 0) := selectedPlaneDirections ∘ q.2.1
  have hRT : 0 < R*T := mul_pos (stagedScale_pos _) (mul_pos (packet7InitialRadius_half_pos w.D) hS)
  letI : Fact (0 < R*T) := ⟨hRT⟩
  have hMass (u : ∀ q : SectorWord 0, VM q.1 0) :
      nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) T κ ρ R R d u ≤
        nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) T κ' ρ R R d u := by
    simp only [nativeJetFamilyMassAt, dite_eq_left hRT]
    exact ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl
      (lintegral_mono fun x => stagedRows_torusWeight_mono (R*T) hκ (R • x))
  exact ⟨(hMass _).trans h.1, (hMass _).trans h.2.1, (hMass _).trans h.2.2.1, h.2.2.2⟩

/-- A common auxiliary word envelope at the larger spatial exponent
also bounds the same words at the working exponent. -/
theorem wordMassAt_mono_spatial
    (w : Window) (κ κ' : ℝ) (hκ : κ ≤ κ') (j : ℕ) (S : ℝ) (hS : 0 < S)
    (v : ∀ q : SectorWord 0, VM q.1 0) (p : PlaneInputIndex) :
    WordMassAt w κ j S hS v p ≤ WordMassAt w κ' j S hS v p := by
  rcases p with ⟨f,m,β,χ⟩
  letI : Fact (0 < ((2 : ℝ)^j)⁻¹*(packet7InitialRadius w.D/2*S)) :=
    ⟨mul_pos (stagedScale_pos _) (mul_pos (packet7InitialRadius_half_pos w.D) hS)⟩
  exact lintegral_mono fun x => stagedRows_torusWeight_mono _ hκ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
