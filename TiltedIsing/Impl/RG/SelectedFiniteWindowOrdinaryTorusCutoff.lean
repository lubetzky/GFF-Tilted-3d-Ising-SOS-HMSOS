-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryInductionStep
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryTorusContactCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedBranchCutoff
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedCutoffLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import TiltedIsing.Impl.Reference.LabelledContacts
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import all TiltedIsing.Impl.RG.SelectedFiniteWindowFixedTorusFibreVariation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSeedVolumePassage

/-! # The ordinary signed successor through the physical UV cutoff -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem finiteWindowKineticContacts_tendsto_of_ratio
    (a : ℕ → ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (h₀ : 1+a₀ ≠ 0)
    (l : NativePositionLocalLabel 0) :
    Tendsto (fun N => finiteWindowKineticContacts (a N) 0 l)
      atTop (𝓝 (finiteWindowKineticContacts a₀ 0 l)) := by
  classical
  have h := ((tendsto_const_nhds.add ha).inv₀ h₀).mul ha
  rcases l with ⟨β,slot⟩ | β
  · cases slot with
    | none => simp [finiteWindowKineticContacts]
    | some slot =>
      rcases slot with ⟨field,axis⟩
      let c : ℂ := if axis = 0 then 1 else Complex.I * (if (β 0).1 then 1 else -1)
      have hK (z : ℂ) : finiteWindowKineticContacts z 0 (.inl (β,some (field,axis))) =
          if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then (1+z)⁻¹*z*c else 0 := rfl
      by_cases he : field = 1 ∧ β = nativePositionLocalPairColors (β 0).1
      · simp_rw [hK,ite_eq_left he]
        exact h.mul_const c
      · simp_rw [hK,ite_eq_right he]
        exact tendsto_const_nhds
  · simp [finiteWindowKineticContacts]

/-- With a summable price on the individual retained cuts, the actual
physical ordinary successor has a cutoff-free signed word table.
The table retains the cutoff limit of each restored contact, including
the kinetic atom evaluated at the limiting outgoing ratio. -/
theorem StagedOrdinaryTorusStepAtRatio.exists_cutoffWords_of_pricedCuts
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (κ ρ aIn : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (haIn : 0 < aIn)
    (z a : ℕ → ℂ) (z₀ a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : 1+a₀ ≠ 0)
    (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0) (u₀ : ∀ q : SectorWord 0, VM q.1 0)
    (e : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (he : (∑' p, e p) < ⊤) :
    let T := packet7InitialRadius D/2*L
    let R := stagedScale j
    let hR := stagedScale_pos j
    let hT := mul_pos (packet7InitialRadius_half_pos D) hL
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let raw (z : ℂ) (u : ∀ q : SectorWord 0, VM q.1 0) (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L)
        (finiteWindowOrdinaryAsPlaneWords u) p.2
    (∀ᶠ N : ℕ in atTop, StagedOrdinaryTorusStepAtRatio D L hL j (z N) (a N) (u N) (v N)) →
    (∀ᶠ N : ℕ in atTop, ρ * Real.sqrt (‖(1 + a N)⁻¹‖/2) ≤ aIn ∧
      ∀ p, nativeJetMass T κ aIn R R (dirs p) (raw (z N) (u N) p) ≤ e p) →
    (∀ p, Tendsto (fun N => VectorMeasure.etvDist (raw (z N) (u N) p) (raw z₀ u₀ p)) atTop (𝓝 0)) →
    ∃ v₀ : ∀ q : SectorWord 0, VM q.1 0,
      StagedOrdinaryTorusStepAtRatio D L hL j z₀ a₀ u₀ v₀ ∧
      ∀ q, 0 < q.1 → Tendsto (fun N =>
        letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
        ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • x) ∂(v N q - v₀ q).variation) atTop (𝓝 0) := by
  classical
  intro T R hR hT I K dirs raw hSteps hRaw hLim
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let G := nativePositionTrimGeometryT T R hR
  let trim (p : I) := (K p).trim (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    (nativePositionSourceDegree_le 0)
  let labels := nativePositionLocalWordLabels
  let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
  let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
  let colors : ∀ p : S, Fin (f p) → Bool × Bool
    | .inl p => (K p.1).colors
    | .inr p => labels.colors 0 p
  let d : ∀ p : S, Fin (f p) → List (Fin 2)
    | .inl p => (trim p.1).directions p.2
    | .inr p => labels.directions 0 p
  let hd : ∀ (p : S) (l : Fin (f p)), (d p l).length ≤ 2 := fun p l => by
    rcases p with ⟨p,t⟩ | p
    · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
        ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
    · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
  let tag (p : S) : SectorWord 0 :=
    ⟨f p, (fun l => (colors p l, receiverJet (d p l) (hd p l))), Fin.elim0⟩
  let atom (z a : ℂ) (u : ∀ q : SectorWord 0, VM q.1 0) (l : NativePositionLocalLabel 0) :=
    (∑' p, nativePositionContactAmplitude (trim p) G (K p).colors (1+a) (raw z u p) l) -
      finiteWindowKineticContacts a 0 l
  let row (z a : ℂ) (u : ∀ q : SectorWord 0, VM q.1 0) :
      ∀ b : S, VM (tag b).1 0
    | .inl b => nativePositionTrimFamily trim G (1+a) (raw z u) b
    | .inr l => VectorMeasure.dirac 0 (atom z a u l)
  have hPos (b : S) : 0 < (tag b).1 := by
    rcases b with ⟨p,b⟩ | (l | l)
    · exact (K p).degree_pos
    · exact Nat.zero_lt_succ _
    · exact Nat.zero_lt_succ _
  have hOrder (b : S) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (tag b).2.1) = ordinaryJetOrder (d b) :=
    Finset.sum_congr rfl fun i _ => (List.perm_iff_count.mpr (receiverJet_counts _ _ _)).length_eq
  have hFinite (p : I) : ∀ᶠ N : ℕ in atTop, IsFiniteMeasure (raw (z N) (u N) p).variation :=
    hRaw.mono fun N hN =>
      isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ aIn R R hκ.le haIn hR (K p).degree_pos
        (dirs p) _ ((hN.2 p).trans_lt ((ENNReal.le_tsum p).trans_lt he))
  have hFinal (p : I) : IsFiniteMeasure (raw z₀ u₀ p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ aIn R R hκ.le haIn hR (K p).degree_pos
      (dirs p) _ ((nativeJetMass_limit_le_of_fixedTorus_etvDist (K p).degree_pos T κ aIn R (dirs p)
        (fun N => raw (z N) (u N) p) (raw z₀ u₀ p) (e p) (hRaw.mono fun _ hN => hN.2 p)
        (hLim p)).trans_lt ((ENNReal.le_tsum p).trans_lt he))
  have hAtoms (l : NativePositionLocalLabel 0) :
      Tendsto (fun N => atom (z N) (a N) (u N) l) atTop (𝓝 (atom z₀ a₀ u₀ l)) :=
    (ordinaryTorusContact_cutoff_tendsto_of_pricedCuts trim (fun p => (K p).degree_pos) (fun p => (K p).colors)
      T κ R aIn hT hR hκ haIn (fun N => 1+a N) (1+a₀) (tendsto_const_nhds.add ha) ha₀
      (fun N => raw (z N) (u N)) (raw z₀ u₀) e he (hRaw.mono fun _ hN => hN.2) hLim l).sub
      (finiteWindowKineticContacts_tendsto_of_ratio a a₀ ha ha₀ l)
  have hRowLim (b : S) : Tendsto (fun N => VectorMeasure.etvDist (row (z N) (a N) (u N) b)
      (row z₀ a₀ u₀ b)) atTop (𝓝 0) := by
    rcases b with ⟨p,b⟩ | l
    · let U (N : ℕ) := if IsFiniteMeasure (raw (z N) (u N) p).variation then raw (z N) (u N) p else raw z₀ u₀ p
      letI : IsFiniteMeasure (raw z₀ u₀ p).variation := hFinal p
      letI (N : ℕ) : IsFiniteMeasure (U N).variation := by
        by_cases hN : IsFiniteMeasure (raw (z N) (u N) p).variation
        · simpa only [U,if_pos hN] using hN
        · simp only [U,if_neg hN]; infer_instance
      have hEq : ∀ᶠ N : ℕ in atTop, raw (z N) (u N) p = U N :=
        (hFinite p).mono fun _ hN => (ite_eq_left hN).symm
      have ht := nativePositionTrimBranch_cutoff_tendsto_of_etvDist (trim p) (K p).degree_pos b
        T R κ hT hR hκ U (raw z₀ u₀ p) ((hLim p).congr' (hEq.mono fun _ hN =>
          congrArg (fun μ => VectorMeasure.etvDist μ (raw z₀ u₀ p)) hN))
        a a₀ ha ha₀
      refine ht.congr' (hEq.mono fun N hN => ?_)
      change VectorMeasure.etvDist (((1+a N)⁻¹^((K p).degree/2)) • (trim p).measure G (U N) b)
        (((1+a₀)⁻¹^((K p).degree/2)) • (trim p).measure G (raw z₀ u₀ p) b) = _
      rw [← hN]
      rfl
    · let x : Pos (tag (.inr l)).1 0 := 0
      letI : IsFiniteMeasure (VectorMeasure.dirac x (1 : ℂ)).variation := ⟨by simp [VectorMeasure.variation_dirac]⟩
      have h := seed_etvDist_smul_tendsto (hAtoms l)
        (V := VectorMeasure.dirac x (1 : ℂ)) inferInstance
        (U := fun _ => VectorMeasure.dirac x (1 : ℂ)) (by simp)
      simpa only [vectorMeasure_smul_dirac,mul_one,row,x] using h
  let atomPrice (l : NativePositionLocalLabel 0) := ENNReal.ofReal
    (ρ^(f (.inr l)) * (Real.sqrt (R/2))^(f (.inr l)) *
      (R/2)^(ordinaryJetOrder (d (.inr l))) / (R/2)^2) *
      ENNReal.ofReal (‖atom z₀ a₀ u₀ l‖+1)
  let E : S → ℝ≥0∞ := Sum.elim
    (fun b => (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e b.1) atomPrice
  have hE : (∑' p, E p) < ⊤ := by
    rw [show (∑' p, E p) = (∑' b : NativePositionTrimFamilyLabel trim,
        (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ)) * e b.1) + ∑' l, atomPrice l
      from ENNReal.summable.tsum_sum ENNReal.summable]
    apply ENNReal.add_lt_top.mpr
    refine ⟨(finiteWindowTrimBranchPrice_tsum_le trim κ e).trans_lt (by finiteness),?_⟩
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun l _ => by dsimp [atomPrice]; finiteness
  have hAtomBound : ∀ᶠ N : ℕ in atTop, ∀ l, ‖atom (z N) (a N) (u N) l‖ ≤ ‖atom z₀ a₀ u₀ l‖+1 :=
    eventually_all.mpr fun l =>
      ((hAtoms l).norm.eventually_lt_const (lt_add_one _)).mono fun _ hN => hN.le
  have hRow : ∀ᶠ N : ℕ in atTop, ∀ b,
      nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ (tag b).2.1)
        (row (z N) (a N) (u N) b) ≤ E b := by
    filter_upwards [hRaw,hAtomBound] with N hN hA b
    simp only [nativeJetMass,hOrder]
    change nativeJetMass T κ ρ (R/2) (R/2) (d b) (row (z N) (a N) (u N) b) ≤ E b
    rcases b with ⟨p,b⟩ | l
    · letI : IsFiniteMeasure (raw (z N) (u N) p).variation :=
        isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ aIn R R hκ.le haIn hR (K p).degree_pos
          (dirs p) _ ((hN.2 p).trans_lt ((ENNReal.le_tsum p).trans_lt he))
      exact finiteWindowTrimBranch_mass_le_of_pretrimPrice (K p).degree_pos (K p).degree_even
        (trim p) b T κ ρ R aIn hR hκ hρ.le (1+a N) hN.1 (raw (z N) (u N) p) (e p) (hN.2 p)
    · change nativeJetMass T κ ρ (R/2) (R/2) (d (.inr l)) (VectorMeasure.dirac 0 (atom (z N) (a N) (u N) l)) ≤ _
      rw [nativeJetMass_dirac_contact ⟨.inl ⟨0,hPos (.inr l)⟩⟩]
      exact mul_le_mul' le_rfl (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hA l))
  obtain ⟨v₀,hSigned,_,_,_,hDiff⟩ := finiteWindowPreparedFibre_cutoff_of_rowLimits T κ ρ (R/2)
    hκ.le hρ (half_pos hR) tag hPos (fun N => row (z N) (a N) (u N)) (row z₀ a₀ u₀)
    v E hE hSteps hRow hRowLim
  exact ⟨v₀,hSigned,hDiff⟩

/-- At a fixed period, propagate ordinary word convergence through the
actual grouped successor on the limiting adjacent ratios. -/
theorem finiteWindowOrdinaryTorusCutoff_succ_of_preparedWords
    (D : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (κ ρ aIn : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (haIn : 0 < aIn)
    (z a : ℕ → ℂ) (z₀ a₀ : ℂ) (hz : Tendsto z atTop (𝓝 z₀)) (hz₀ : ‖z₀‖ < 1/2)
    (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : 1+a₀ ≠ 0)
    (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0) (u₀ : ∀ q : SectorWord 0, VM q.1 0)
    (e : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (he : (∑' p, e p) < ⊤) :
    let T := packet7InitialRadius D/2*L
    let R := stagedScale j
    let hR := stagedScale_pos j
    let hT := mul_pos (packet7InitialRadius_half_pos D) hL
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let raw (z : ℂ) (u : ∀ q : SectorWord 0, VM q.1 0) (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L)
        (finiteWindowOrdinaryAsPlaneWords u) p.2
    (∀ᶠ N : ℕ in atTop, ∀ p : SelectedScalarInputWord,
      IsFiniteMeasure (u N ⟨p.1.val,p.2,Fin.elim0⟩).variation) →
    (∀ p : SelectedScalarInputWord, Tendsto (fun N => VectorMeasure.etvDist
      (u N ⟨p.1.val,p.2,Fin.elim0⟩) (u₀ ⟨p.1.val,p.2,Fin.elim0⟩)) atTop (𝓝 0)) →
    (∀ᶠ N : ℕ in atTop, StagedOrdinaryTorusStepAtRatio D L hL j (z N) (a N) (u N) (v N)) →
    (∀ᶠ N : ℕ in atTop, ρ * Real.sqrt (‖(1 + a N)⁻¹‖/2) ≤ aIn ∧
      ∀ p, nativeJetMass T κ aIn R R (dirs p) (raw (z N) (u N) p) ≤ e p) →
    ∃ v₀ : ∀ q : SectorWord 0, VM q.1 0,
      StagedOrdinaryTorusStepAtRatio D L hL j z₀ a₀ u₀ v₀ ∧
      ∀ q, 0 < q.1 → Tendsto (fun N =>
        letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
        ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • x) ∂(v N q - v₀ q).variation) atTop (𝓝 0) := by
  classical
  intro T R hR hT I K dirs raw hFin hLim hSteps hRaw
  refine StagedOrdinaryTorusStepAtRatio.exists_cutoffWords_of_pricedCuts D L hL j κ ρ aIn
    hκ hρ haIn z a z₀ a₀ ha ha₀ u v u₀ e he hSteps hRaw ?_
  intro p
  let word (k : Fin (p.1+1)) : SectorWord 0 := ⟨(p.2.1 k).1.val,(p.2.1 k).2,Fin.elim0⟩
  let U (N : ℕ) := fun k => u N (word k)
  let V (k : Fin (p.1+1)) := u₀ (word k)
  have hF : ∀ᶠ N : ℕ in atTop, ∀ k, IsFiniteMeasure (U N k).variation :=
    hFin.mono fun N hN k => hN (p.2.1 k)
  have hLims (k) : Tendsto (fun N => VectorMeasure.etvDist (U N k) (V k)) atTop (𝓝 0) :=
    hLim (p.2.1 k)
  letI (k : Fin (p.1+1)) : IsFiniteMeasure (V k).variation := by
    obtain ⟨N,hN,hD⟩ := (hF.and ((hLims k).eventually_lt_const ENNReal.zero_lt_top)).exists
    letI := hN k
    exact finiteVariation_of_etvDist_lt_top _ (U N k) (by rwa [VectorMeasure.etvDist_comm])
  let U' (N : ℕ) := if ∀ k, IsFiniteMeasure (U N k).variation then U N else V
  letI (N : ℕ) (k : Fin (p.1+1)) : IsFiniteMeasure (U' N k).variation := by
    by_cases h : ∀ k, IsFiniteMeasure (U N k).variation
    · simpa only [U',if_pos h] using h k
    · rw [show U' N = V from if_neg h]; infer_instance
  have hEq : ∀ᶠ N : ℕ in atTop, U' N = U N := hF.mono fun N hN => if_pos hN
  letI : Fact (0 < T) := ⟨hT⟩
  have ht := finiteWindowRetainedCut_etvDist_tendsto_of_cutoff_and_ratio D hL j z z₀ hz₀ hz
    (K p) 0 (fun k => selectedPlaneDirections ∘ (p.2.1 k).2) (Fin.elim0 : Fin 0 → Σ k : Fin (p.1+1), Fin 0)
    ((p.1+1 : ℂ)⁻¹) U' V (fun k => (hLims k).congr' (hEq.mono fun _ hN =>
      congrArg (fun F => VectorMeasure.etvDist (F k) (V k)) hN.symm))
  refine ht.congr' (hEq.mono fun N hN => ?_)
  dsimp only at ⊢
  rw [hN]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
