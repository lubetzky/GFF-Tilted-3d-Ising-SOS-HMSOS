-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneTaylorLocalizedRows
public import TiltedIsing.Impl.Reference.PlaneTrimLeaf
public import TiltedIsing.Impl.Reference.PositionShellWithContacts
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
import TiltedIsing.Impl.Reference.PlaneWickTerm
import Mathlib.Tactic

@[expose] public section
open Classical MeasureTheory Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
noncomputable section

section SourcePin
variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

private theorem sourcePinnedTaylorJet {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] (k : ℕ)
    (u : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ((Fin f ⊕ Fin 1) → ℝ × ℝ)) (hu : Measurable u)
    (m : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ℝ) (hm : Measurable m) (him : Integrable m U.variation)
    (μ : (Fin f ⊕ Fin 1) → ReferenceSamplingPlane) :
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 1) (v := 0) P hs
        (referencePlanar_p115_taylorJetMeasure k U u m) μ =
      ∫ᵛ x, m x • segmentIntegral k (planeLeafExponent P hs μ (u x))
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  unfold planeLeafReadout
  have h := referencePlanar_p115_taylorJetMeasure_pair k U u hu m hm him
    (planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 1) (v := 0) P hs μ)
    (measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 1) (v := 0) P hs μ) 1
    (fun y => (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 1) (v := 0) P hs μ y).le)
  refine h.trans ?_
  refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [segmentIntegral]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [planeLeafPhase_eq_exp, planeLeafExponent_smul]
/-- The derivative factors of the branch `(i, a)`: only the slot `i` carries a derivative. -/
private theorem sourcePinnedFactor {f : ℕ}
    (μ : (Fin f ⊕ Fin 1) → ReferenceSamplingPlane) (k : Fin f × Fin 2) :
    ∏ l : Fin f, planeDerivFactor P hs (μ (.inl l)) (nativeSquareFirstTrimDirs k l) =
      planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) := by
  rw [Finset.prod_eq_single k.1]
  · simp [nativeSquareFirstTrimDirs, planeDerivFactor]
  · intro l _ hl
    simp [nativeSquareFirstTrimDirs, planeDerivFactor, hl]
  · simp
/-- The source phase is retained. Only the total slot momentum must vanish. -/
theorem sourcePinnedLeafSum {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l, Integrable (fun x : (Fin f ⊕ Fin 1) → ℝ × ℝ => ‖x l - x (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1)‖) U.variation)
    (μ : (Fin f ⊕ Fin 1) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ k : Fin f × Fin 2,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 1) (v := 0) P hs
        (nativePositionFirstTaylorRow (referenceUV_reanchor (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1)) U k)
        (nativeSquareFirstTrimDirs k) μ =
      planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 1) (v := 0) P hs U μ -
        U Set.univ := by
  classical
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hB
  set u : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ((Fin f ⊕ Fin 1) → ℝ × ℝ) := referenceUV_reanchor (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1) with hu
  have hum : Measurable u := referenceUV_reanchor_measurable (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1)
  set Φ : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ℂ := fun x => planeLeafExponent P hs μ (u x) with hΦ
  have hΦc : Continuous Φ := (continuous_planeLeafExponent P hs μ).comp (by
    refine continuous_pi fun l => ?_
    exact (continuous_apply l).sub (continuous_apply (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1)))
  -- the coordinate functions of the displacements
  let m (k : Fin f × Fin 2) : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ℝ :=
    fun x => (![(u x (.inl k.1)).1, (u x (.inl k.1)).2] : Fin 2 → ℝ) k.2
  have hmc (k : Fin f × Fin 2) : Continuous (m k) := by
    have h1 : Continuous fun x : (Fin f ⊕ Fin 1) → ℝ × ℝ => (u x (.inl k.1)) :=
      (continuous_apply _).sub (continuous_apply (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1))
    obtain ⟨i, a⟩ := k
    fin_cases a
    · exact h1.fst
    · exact h1.snd
  have hmi (k : Fin f × Fin 2) : Integrable (m k) U.variation := by
    refine (hmom (.inl k.1)).mono' (hmc k).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨i, a⟩ := k
    have h1 : ‖(u x (.inl i)).1‖ ≤ ‖x (.inl i) - x (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1)‖ := by
      have := norm_fst_le (u x (.inl i)); simpa [hu, referenceUV_reanchor] using this
    have h2 : ‖(u x (.inl i)).2‖ ≤ ‖x (.inl i) - x (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1)‖ := by
      have := norm_snd_le (u x (.inl i)); simpa [hu, referenceUV_reanchor] using this
    fin_cases a
    · exact h1
    · exact h2
  -- each branch
  have hbranch (k : Fin f × Fin 2) :
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 1) (v := 0) P hs
        (nativePositionFirstTaylorRow u U k) (nativeSquareFirstTrimDirs k) μ =
      ∫ᵛ x, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        ((m k x : ℂ) * segmentIntegral 0 (Φ x)) ∂[B; U] := by
    unfold planeLeafSymbolTerm
    rw [sourcePinnedFactor]
    unfold nativePositionFirstTaylorRow
    rw [sourcePinnedTaylorJet P hs U 0 u hum (m k) (hmc k).measurable (hmi k) μ]
    rw [← referenceUV_pair_const_mul]
    · refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Complex.real_smul]
      rfl
    · have hseg (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) : ‖segmentIntegral 0 (Φ x)‖ ≤ 1 :=
        norm_segmentIntegral_le_one 0 (planeLeafExponent_re P hs μ (u x))
      refine (hmi k).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have : Continuous fun x => m k x • segmentIntegral 0 (Φ x) :=
          (hmc k).smul ((continuous_segmentIntegral 0).comp hΦc)
        exact this.aestronglyMeasurable
      · rw [norm_smul]
        calc ‖m k x‖ * ‖segmentIntegral 0 (Φ x)‖ ≤ ‖m k x‖ * 1 :=
              mul_le_mul_of_nonneg_left (hseg x) (norm_nonneg _)
          _ = ‖m k x‖ := mul_one _
  have hseg (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) : ‖segmentIntegral 0 (Φ x)‖ ≤ 1 :=
    norm_segmentIntegral_le_one 0 (planeLeafExponent_re P hs μ (u x))
  have hint (k : Fin f × Fin 2) : U.Integrable (fun x =>
      planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        ((m k x : ℂ) * segmentIntegral 0 (Φ x))) := by
    refine ((hmi k).norm.const_mul ‖planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2)‖).mono' ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · have : Continuous fun x => planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
          ((m k x : ℂ) * segmentIntegral 0 (Φ x)) :=
        continuous_const.mul ((Complex.continuous_ofReal.comp (hmc k)).mul
          ((continuous_segmentIntegral 0).comp hΦc))
      exact this.aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_real]
      calc ‖planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2)‖ * (‖m k x‖ *
            ‖segmentIntegral 0 (Φ x)‖) ≤ ‖planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2)‖ *
            (‖m k x‖ * 1) := by gcongr; exact hseg x
        _ = _ := by rw [mul_one]
  -- the pointwise sum
  have hpt (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) :
      ∑ k : Fin f × Fin 2, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        ((m k x : ℂ) * segmentIntegral 0 (Φ x)) =
      Complex.exp (planeLeafExponent P hs μ x) - 1 := by
    have h1 : ∑ k : Fin f × Fin 2, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        (m k x : ℂ) = Φ x := by
      rw [Fintype.sum_prod_type]
      have hz : u x (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1) = 0 := sub_self _
      simp only [hΦ, planeLeafExponent, Fintype.sum_sum_type, Fin.sum_univ_one, hz, map_zero,
        add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact planeLinePairing_coords_sum P hs (μ (.inl i)) (u x (.inl i))
    calc _ = (∑ k : Fin f × Fin 2, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
          (m k x : ℂ)) * segmentIntegral 0 (Φ x) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = Φ x * segmentIntegral 0 (Φ x) := by rw [h1]
      _ = Complex.exp (Φ x) - 1 := mul_integral_exp_segment (Φ x)
      _ = _ := by rw [hΦ]; simp only [hu, planeLeafExponent_reanchor P hs μ hμ (Sum.inr (0 : Fin 1) : Fin f ⊕ Fin 1) x]
  simp_rw [hbranch]
  rw [← VectorMeasure.integral_finsetSum (B := B) Finset.univ (fun k _ => hint k)]
  simp_rw [hpt]
  have hexp : U.Integrable (fun x => Complex.exp (planeLeafExponent P hs μ x)) := by
    refine Integrable.of_bound (C := 1) (continuous_planeLeafExponent P hs μ).cexp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp, planeLeafExponent_re P hs μ x, Real.exp_zero]
  rw [VectorMeasure.integral_fun_sub hexp (integrable_const (1 : ℂ))]
  unfold planeLeafReadout
  have hread : ∫ᵛ y, planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 1) (v := 0) P hs μ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; U] =
      ∫ᵛ x, Complex.exp (planeLeafExponent P hs μ x) ∂[B; U] := by
    refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact planeLeafPhase_eq_exp P hs μ x
  rw [hread, VectorMeasure.integral_const]
  simp [hB]

end SourcePin

variable {f m : ℕ}
abbrev ReceiverLegs (f : ℕ) := Fin f → SelectedPlaneLeg

/-- The square-chart symbol, retaining all source slots. -/
def receiverLeaf (D : AdaptedInfraredCutoffData) (U : VM f m)
    (d : Fin f → List (Fin 2)) (p : Slots f m → Plane) : ℂ :=
  planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
    (packet7C3Parameters D) (packet7C3PositionScale_pos D) U d p

/-- Taylor polynomial removed at the receiving end. -/
def receiverLocal (D : AdaptedInfraredCutoffData) (d : Fin f → List (Fin 2)) :
    ∀ {m : ℕ}, VM f m → (Slots f m → Plane) → ℂ
  | 0, U, p => planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D) d U p
  | 1, U, _ => if f = 2 ∧ ordinaryJetOrder d = 0 then U univ else 0
  | Nat.succ (Nat.succ _), _, _ => 0

theorem receiverTrim_leaf (D : AdaptedInfraredCutoffData) {d : Fin f → List (Fin 2)}
    (t : NativePositionTrim f m d) (U : VM f m) [IsFiniteMeasure U.variation]
    (h₂ : ∀ a b, Integrable (fun x : Pos f m => ‖x a - x b‖ ^ 2) U.variation)
    (p : Slots f m → Plane) (hp : ∑ a, p a = 0) :
    ∑ b : t.Branch, receiverLeaf D (t.measure nativePositionTrimGeometryP U b)
        (t.directions b) p =
      receiverLeaf D U d p - receiverLocal D d U p := by
  cases m with
  | zero =>
    rw [receiverLocal]
    exact planeTrim_leafSum (packet7C3Parameters D) (packet7C3PositionScale_pos D) t U h₂ p hp
  | succ m =>
    cases t with
    | keep hk =>
      have h : receiverLocal D d U p = 0 := by
        cases m with
        | zero =>
          rw [receiverLocal, ite_eq_right]
          rintro ⟨hf,hd⟩
          omega
        | succ => rw [receiverLocal]
      rw [h, sub_zero]
      refine (Fintype.sum_equiv (Equiv.refl Unit) _ (fun _ => receiverLeaf D U d p)
        (fun _ => rfl)).trans ?_
      simp
    | quadratic _ hm _ | slope _ hm _ | quartic _ hm _ => omega
    | marked hf hm hd =>
      have hm0 : m = 0 := by omega
      subst m
      have h := sourcePinnedLeafSum (packet7C3Parameters D) (packet7C3PositionScale_pos D) U
        (fun l => integrable_norm_of_sq (g := fun x : Pos f 1 => x l - x (.inr 0))
          (((continuous_apply l).sub (continuous_apply (Sum.inr (0 : Fin 1) : Slots f 1))).aestronglyMeasurable)
          (h₂ l (.inr 0))) p hp
      have h0 : receiverLeaf D U d p =
          planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 1) (v := 0)
            (packet7C3Parameters D) (packet7C3PositionScale_pos D) U p := by
        simp [receiverLeaf, planeLeafSymbolTerm, (ordinaryJetOrder_eq_zero_iff d).mp hd,
          planeDerivFactor]
      rw [receiverLocal, ite_eq_left ⟨hf,hd⟩, h0, ← h]
      exact Fintype.sum_equiv (Equiv.refl (Fin f × Fin 2)) _ _ (fun _ => rfl)

/-- Ordinary contacts are in receiving units. Convert the stored marked contact once,
with the selected edge colour and the bare density calibration. -/
def receiverContact (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (j : ℕ) : SelectedPlaneWords := fun f m β col =>
  VectorMeasure.dirac 0 (match f, m, β, col with
    | 4, 0, b, _ => if ∀ k, (b k).2 = JetMultiIndex.zero then
        nativePositionPrescribedOrdinaryContacts D g j (.inr (fun k => (b k).1)) else 0
    | 2, 1, b, r => if ∀ k, (b k).2 = JetMultiIndex.zero then
        ∑ ω : Bool, let w : ℤˣ := if ω then 1 else -1
          c (r 0) ω / packet9InitialDensity D g w * (nativeDivisor D g j)⁻¹ *
            nativePositionPrescribedMarkedContacts D g w j (fun k => (b k).1)
      else 0
    | _, _, _, _ => 0)

def receiverJet (d : List (Fin 2)) (h : d.length ≤ 2) : JetMultiIndex :=
  ⟨fun a => d.count a, by rw [Fin.sum_univ_two, list_count_fin_two]; exact h⟩

private theorem receiverJet_counts (a : Bool × Bool) (d : List (Fin 2)) (h : d.length ≤ 2)
    (i : Fin 2) : (selectedPlaneDirections (a, receiverJet d h)).count i = d.count i := by
  fin_cases i <;> simp [selectedPlaneDirections, receiverJet, List.count_replicate]

variable (he : Even f) (hf : 0 < f) (hm : m ≤ 2)

def receiverTrim (he : Even f) (hf : 0 < f) (hm : m ≤ 2) (β : ReceiverLegs f) :=
  nativePositionTrimOfPositiveAtMostTwo (selectedPlaneDirections ∘ β) he hf hm

abbrev ReceiverBranch (he : Even f) (hf : 0 < f) (hm : m ≤ 2) :=
  Σ β : ReceiverLegs f, (receiverTrim he hf hm β).Branch

/-- Public bound for the jet constructor, following the private branch analysis
in Packet7R1PositionShellAssembly. -/
theorem receiverCap {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (hDirs : ∀ i, (dirs i).length ≤ 2)
    (b : trim.Branch) (i : Fin f) : (trim.directions b i).length ≤ 2 := by
  cases trim with
  | keep => exact hDirs i
  | quadratic hF _ _ =>
    subst f
    fin_cases i <;> simp [NativePositionTrim.directions, nativeSquareQuadraticDirs]
  | slope hF _ hOrder =>
    subst f
    simp only [ordinaryJetOrder, Fin.sum_univ_two] at hOrder
    change (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) b i).length ≤ 2
    fin_cases i
    · simpa [nativeSquareQuadraticSlopeDirs] using hDirs 0
    · change (dirs 1).length + 1 ≤ 2
      omega
  | quartic =>
    simp only [NativePositionTrim.directions, nativeSquareFirstTrimDirs]
    split <;> simp
  | marked =>
    simp only [NativePositionTrim.directions, nativeSquareFirstTrimDirs]
    split <;> simp

def receiverLabel (i : ReceiverBranch he hf hm) : ReceiverLegs f := fun k =>
  let t := receiverTrim he hf hm i.1
  ((i.1 k).1, receiverJet (t.directions i.2 k)
    (receiverCap t (fun l => selectedPlaneDirections_length_le_two (i.1 l)) i.2 k))

def receiverBranchRow (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (i : ReceiverBranch he hf hm) : VM f m :=
  (receiverTrim he hf hm i.1).measure nativePositionTrimGeometryP (U f m i.1 col) i.2

theorem receiverLabel_order (i : ReceiverBranch he hf hm) :
    ordinaryJetOrder (selectedPlaneDirections ∘ receiverLabel he hf hm i) =
      ordinaryJetOrder ((receiverTrim he hf hm i.1).directions i.2) := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [Function.comp_apply, receiverLabel, ← list_count_fin_two, receiverJet_counts]

/-- Group the signed branches by field jets at fixed ordered source colours. -/
def receiverWords (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (j : ℕ) (v : SelectedPlaneWords) : SelectedPlaneWords := fun f m β col =>
  if h : Even f ∧ 0 < f ∧ m ≤ 2 then
    (∑ i : {i : ReceiverBranch h.1 h.2.1 h.2.2 //
        receiverLabel h.1 h.2.1 h.2.2 i = β},
      receiverBranchRow h.1 h.2.1 h.2.2 (prepared D g j v) col i.val) +
      receiverContact D g c j f m β col
  else 0

private theorem receiverLeaf_group (D : AdaptedInfraredCutoffData)
    {I : Type} [Fintype I] (q : I → ReceiverLegs f) (U : I → VM f m)
    (C : ReceiverLegs f → VM f m) (hU : ∀ i, IsFiniteMeasure (U i).variation)
    (hC : ∀ β, IsFiniteMeasure (C β).variation)
    (w : ReceiverLegs f → ℂ) (p : Slots f m → Plane) :
    (∑ β, w β * receiverLeaf D ((∑ i : {i // q i = β}, U i.val) + C β)
      (selectedPlaneDirections ∘ β) p) =
      (∑ i, w (q i) * receiverLeaf D (U i) (selectedPlaneDirections ∘ q i) p) +
      ∑ β, w β * receiverLeaf D (C β) (selectedPlaneDirections ∘ β) p := by
  let P := packet7C3Parameters D
  let hs := packet7C3PositionScale_pos D
  let φ := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0) P hs p
  have hi (V : VM f m) (h : IsFiniteMeasure V.variation) : V.Integrable φ :=
    Integrable.of_bound (measurable_planeLeafPhase (r := 0) (f := fun _ => f)
      (src := fun _ => m) (v := 0) P hs p).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y => (norm_planeLeafPhase (r := 0) (f := fun _ => f)
          (src := fun _ => m) (v := 0) P hs p y).le)
  rw [← Fintype.sum_fiberwise q (fun i =>
    w (q i) * receiverLeaf D (U i) (selectedPlaneDirections ∘ q i) p), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hb (i : {i // q i = β}) (_ : i ∈ Finset.univ) : (U i.val).Integrable φ :=
    hi _ (hU i.val)
  unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
  rw [VectorMeasure.integral_add_vectorMeasure
    (VectorMeasure.Integrable.finsetSum_vectorMeasure hb) (hi _ (hC β)),
    VectorMeasure.integral_finsetSum_vectorMeasure hb, mul_add, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by rw [i.property])

theorem receiverSum (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (j : ℕ) (v : SelectedPlaneWords) (col : Fin m → Fin 3)
    (w : (Fin f → Bool × Bool) → ℂ) (p : Slots f m → Plane) (hp : ∑ a, p a = 0)
    (hU : ∀ β : ReceiverLegs f, let U := prepared D g j v f m β col
      IsFiniteMeasure U.variation ∧
      ∀ a b, Integrable (fun x : Pos f m => ‖x a - x b‖ ^ 2) U.variation)
    (hb : ∀ i : ReceiverBranch he hf hm,
      IsFiniteMeasure (receiverBranchRow he hf hm (prepared D g j v) col i).variation) :
    let W (β : ReceiverLegs f) := w (fun k => (β k).1)
    let A (U : SelectedPlaneWords) := ∑ β, W β * receiverLeaf D (U f m β col)
      (selectedPlaneDirections ∘ β) p
    A (receiverWords D g c j v) =
      (A (prepared D g j v) - ∑ β, W β * receiverLocal D (selectedPlaneDirections ∘ β)
        (prepared D g j v f m β col) p) + A (receiverContact D g c j) := by
  intro W A
  have hc (β : ReceiverLegs f) :
      IsFiniteMeasure (receiverContact D g c j f m β col).variation := by
    unfold receiverContact
    infer_instance
  have h := receiverLeaf_group D (receiverLabel he hf hm)
    (receiverBranchRow he hf hm (prepared D g j v) col)
    (fun β => receiverContact D g c j f m β col) hb hc W p
  unfold A
  simp only [receiverWords, dite_eq_left (show Even f ∧ 0 < f ∧ m ≤ 2 from ⟨he,hf,hm⟩)]
  refine h.trans (congrArg (· + _) ?_)
  rw [Fintype.sum_sigma, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  let U := prepared D g j v f m β col
  let t := receiverTrim he hf hm β
  have : IsFiniteMeasure U.variation := (hU β).1
  rw [← mul_sub, ← receiverTrim_leaf D t U (hU β).2 p hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change W β * receiverLeaf D _ (selectedPlaneDirections ∘ receiverLabel he hf hm ⟨β,b⟩) p =
    W β * receiverLeaf D (t.measure nativePositionTrimGeometryP U b) (t.directions b) p
  unfold receiverLeaf planeLeafSymbolTerm
  refine congrArg (W β * ·) (congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_))
  rw [planeDerivFactor_eq, planeDerivFactor_eq]
  simp only [Function.comp_apply, receiverLabel, receiverJet_counts]
  <;> rfl

/-- Exterior readout permutes only the fermions. -/
def receiverAlt (α : Fin f → Bool × Bool) (p : Slots f m → Plane)
    (T : ReceiverLegs f → (Slots f m → Plane) → ℂ) : ℂ :=
  ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
    ∑ β : ReceiverLegs f, (if (fun k => (β k).1) = α ∘ π then (1 : ℂ) else 0) *
      T β (p ∘ Equiv.sumCongr π (Equiv.refl (Fin m)))

def receiverAction (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f m → Plane) : ℂ :=
  receiverAlt α p fun β => receiverLeaf D (U f m β col) (selectedPlaneDirections ∘ β)

def receiverLocalAction (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f m → Plane) : ℂ :=
  receiverAlt α p fun β => receiverLocal D (selectedPlaneDirections ∘ β) (U f m β col)

/-- The only contact input concerns the subtracted polynomial. -/
theorem receiverAction_of_contacts (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (j : ℕ) (v : SelectedPlaneWords) (col : Fin m → Fin 3)
    (α : Fin f → Bool × Bool) (p : Slots f m → Plane) (hp : ∑ a, p a = 0)
    (hU : ∀ β : ReceiverLegs f, let U := prepared D g j v f m β col
      IsFiniteMeasure U.variation ∧
      ∀ a b, Integrable (fun x : Pos f m => ‖x a - x b‖ ^ 2) U.variation)
    (hb : ∀ i : ReceiverBranch he hf hm,
      IsFiniteMeasure (receiverBranchRow he hf hm (prepared D g j v) col i).variation)
    (hc : receiverLocalAction D (prepared D g j v) col α p =
      receiverAction D (receiverContact D g c j) col α p) :
    receiverAction D (receiverWords D g c j v) col α p =
      receiverAction D (prepared D g j v) col α p := by
  have h : receiverAction D (receiverWords D g c j v) col α p =
      (receiverAction D (prepared D g j v) col α p -
        receiverLocalAction D (prepared D g j v) col α p) +
        receiverAction D (receiverContact D g c j) col α p := by
    unfold receiverAction receiverLocalAction receiverAlt
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← mul_sub, ← mul_add]
    exact congrArg ((π.sign : ℂ) * ·) (receiverSum he hf hm D g c j v col
      (fun l => if l = α ∘ π then 1 else 0) _
      ((Equiv.sum_comp (Equiv.sumCongr π (Equiv.refl (Fin m))) p).trans hp) hU hb)
  rwa [hc, sub_add_cancel] at h

/-- One fibre at fixed jets and colours contains the prescribed contact once. -/
abbrev ReceiverFibre (β : ReceiverLegs f) :=
  {i : ReceiverBranch he hf hm // receiverLabel he hf hm i = β} ⊕ Unit

abbrev ReceiverIndex (he : Even f) (hf : 0 < f) (hm : m ≤ 2) :=
  Σ z : ReceiverLegs f × (Fin m → Fin 3), ReceiverFibre he hf hm z.1

def receiverAddress (i : ReceiverIndex he hf hm) : SectorWord m := ⟨f,i.1⟩

def receiverEntry (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (j : ℕ) (v : SelectedPlaneWords) (i : ReceiverIndex he hf hm) : VM f m :=
  Sum.elim (fun b => receiverBranchRow he hf hm (prepared D g j v) i.1.2 b.val)
    (fun _ => receiverContact D g c j f m i.1.1 i.1.2) i.2

theorem receiverGrouped (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (j : ℕ) (v : SelectedPlaneWords) (z : ReceiverLegs f × (Fin m → Fin 3))
    (E : Set (Pos f m)) (_hE : MeasurableSet E) :
    let q := receiverAddress he hf hm
    HasSum (fun i : q ⁻¹' {(⟨f,z⟩ : SectorWord m)} =>
      (cast (congrArg (fun y : SectorWord m => VM y.1 m)
        (show q i.val = ⟨f,z⟩ from i.property)) (receiverEntry he hf hm D g c j v i.val)) E)
      (receiverWords D g c j v f m z.1 z.2 E) := by
  intro q
  let F := q ⁻¹' {(⟨f,z⟩ : SectorWord m)}
  let e : ReceiverFibre he hf hm z.1 → F := fun b => ⟨⟨z,b⟩,rfl⟩
  have bij : Function.Bijective e := by
    constructor
    · intro x y h
      exact eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
    · rintro ⟨⟨z',b⟩,h⟩
      have h' : (⟨f,z'⟩ : SectorWord m) = ⟨f,z⟩ := h
      have hz : z' = z := eq_of_heq (Sigma.mk.inj_iff.mp h').2
      subst z'
      exact ⟨b,rfl⟩
  apply (Equiv.ofBijective e bij).hasSum_iff.mp
  let a (b : ReceiverFibre he hf hm z.1) := receiverEntry he hf hm D g c j v ⟨z,b⟩ E
  have heq : (∑ b, a b) = receiverWords D g c j v f m z.1 z.2 E := by
    rw [Fintype.sum_sum_type]
    simp only [receiverWords, dite_eq_left (show Even f ∧ 0 < f ∧ m ≤ 2 from ⟨he,hf,hm⟩),
      add_apply, FunLike.coe_sum, Finset.sum_apply, Fintype.sum_unique]
    <;> rfl
  rw [← heq]
  refine (hasSum_fintype a).congr_fun fun b => ?_
  have hcast : congrArg (fun y : SectorWord m => VM y.1 m)
      (show q (e b).val = ⟨f,z⟩ from (e b).property) = rfl := Subsingleton.elim _ _
  have ht : (cast (congrArg (fun y : SectorWord m => VM y.1 m)
      (show q (e b).val = ⟨f,z⟩ from (e b).property))
        (receiverEntry he hf hm D g c j v (e b).val)) E = a b := by
    rw [hcast]
    rfl
  exact ht

/-- Apply the activity theorem to these actual fibres. -/
theorem receiverGeometric_of_mass (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (j : ℕ) (v : SelectedPlaneWords)
    (B κ A : ℝ) (hB : 0 ≤ B) (hA : 0 < A) (hA' : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m) (hs : B * (2 * M 0) < 1)
    (hMass : ∀ f m (he : Even f) (hf : 0 < f) (hm : m ≤ 2),
      nativeJetPlaneFamilyMass (m := m) (fun _ : ReceiverIndex he hf hm => f)
        κ (2*A) ((2:ℝ)^j)⁻¹ ((2:ℝ)^j)⁻¹ (fun i => selectedPlaneDirections ∘ i.1.1)
        (receiverEntry he hf hm D g c j v) ≤ ENNReal.ofReal (M m))
    {n m : ℕ} (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3) (hm : m ≤ 2) :
    ∃ K t : ℝ≥0∞, K < ⊤ ∧ t < 1 ∧ ∀ r : ℕ,
      (∑' d : {d : SelectedPlaneShape (m := m) out // d.r = r},
        shapeMajorant B κ j (receiverWords D g c j v) col d.val) ≤ K * t^r := by
  refine geometric_of_groupedReceiverMass.{0} B κ A j (receiverWords D g c j v)
    hB hA hA' M hM hs ?_ out col hm
  intro f m he hf hm'
  exact ⟨ReceiverIndex he hf hm', receiverAddress he hf hm',
    receiverEntry he hf hm' D g c j v, fun i => selectedPlaneDirections ∘ i.1.1,
    fun _ => rfl, receiverGrouped he hf hm' D g c j v, hMass f m he hf hm'⟩

open Filter
open scoped Topology

/-- Selected two-source comparison target. Both exits use the same receiver. -/
def SelectedP180ReceiverAction {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) : Prop :=
  onSelected P fun D g ρ κ L₀ c =>
    ∃ V : State, let R := fun j => receiverWords D g c j (V j)
      RestoredSeed D g c (V 0) ∧ finiteSeedRead D g ρ c ∧ vacuumRatio D g L₀ ∧
      incomingMass D g κ V ∧ absoluteRowsTaylorLocalized D g κ R ∧
      (∀ j f m, Even f → 0 < f → m ≤ 2 → ∀ (col : Fin m → Fin 3)
        (α : Fin f → Bool × Bool) (p : Slots f m → Plane), ∑ a, p a = 0 →
          receiverAction D (R j) col α p =
            receiverAction D (prepared D g j (V j)) col α p) ∧
      (∀ j n m (hn : 0 < n), Even n → m ≤ 2 → ∀ (out : Fin n → SelectedPlaneLeg)
        (col : Fin m → Fin 3) E, MeasurableSet E →
        HasSum (fun d : SelectedPlaneShape (m := m) out =>
          selectedPlaneOccurrenceRow d D g j (R j) col (.inl ⟨0,hn⟩) E)
          (V (j+1) n m out col E)) ∧
      (∀ j E, MeasurableSet E → ∀ col : Colour,
        HasSum (fun o : SelectedP180ShapeHistory =>
          selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E)
          (V j 0 2 Fin.elim0 col E)) ∧
      ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
        let J := coupled c a
        Packet9ScalarUVGerm D g J ∧ Packet9PlaneShellLimits D g J ∧
        ∀ j, (∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (packet9ShellScalarFun D g J j L) 0) ∧
          let μ := V j 0 2 Fin.elim0
          let test := fun (col : Colour) (x : Pos 0 2) (z : Plane) =>
            a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
          (∀ col, IsFiniteMeasure (μ col).variation ∧
            Integrable (fun p : Pos 0 2 × Plane => test col p.1 p.2)
              ((μ col).variation.prod volume)) ∧
          packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
            ∑ col : Colour, ∫ᵛ x, (∫ z : Plane, test col x z) ∂[ContinuousLinearMap.mul ℝ ℂ; μ col]

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
end
