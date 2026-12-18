-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedTorusFibre

/-! # Guarded winding step on the staged ordinary tables -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- At one shell the amplification constant multiplies the incoming defect.
The coefficient of the new winding term multiplies the stronger plane budget.
The signed fibre identities specify the two successors to which the
estimate applies. -/
theorem finiteWindow_stagedOrdinaryWinding_and_torusFibre_of_planeMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η c : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ Q K : ℝ, ∃ θ : ℝ≥0∞, 0 ≤ Q ∧ 0 ≤ K ∧ θ < ⊤ ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g ρ L : ℝ)
          (hL : 0 < L) (N j : ℕ) (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0) (B : ℝ≥0∞),
          let D := packet7C3SelectedChart P i
          let w : Window := ⟨D,L,hL,N⟩
          let T := packet7InitialRadius D/2*w.L
          let R := stagedScale j
          let hR := stagedScale_pos j
          let hT := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
          letI : Fact (0 < T) := ⟨hT⟩
          letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
          let Δ := stagedOrdinaryInputDefect w κ ρ u v j
          16*Real.sqrt Γ ≤ ρ → j < jointStop w → ‖zAt w g j‖ < 1/4 →
          (B+Δ) ≠ 0 → B+Δ < ⊤ → θ*(6*(B+Δ)) ≤ (2 : ℝ≥0∞)⁻¹ →
          (∀ q, q.1 = 0 → v j q = 0) →
          nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) (κ+η) ρ R R
            (fun q => selectedPlaneDirections ∘ q.2.1) (v j) ≤ B →
          let ζ := 1 + zAt w g (j+1)
          let V := finiteWindowOrdinaryAsPlaneWords (v j)
          let atom (l : NativePositionLocalLabel 0) :=
            (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) ζ j V l p) -
              finiteWindowKineticContacts (zAt w g (j+1)) 0 l
          ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 →
          (∃ u', StagedOrdinaryAuxiliaryStep w g L hL j (u j) u') ∧
          (StagedOrdinaryAuxiliaryStep w g L hL j (u j) (u (j+1)) →
          StagedOrdinaryGroupedPlaneStep w.D (zAt w g j) ζ j V atom (v (j+1)) →
          stagedOrdinaryInputDefect w κ ρ u v (j+1) ≤
            ENNReal.ofReal Q * Δ + ENNReal.ofReal (Real.exp (-c * Real.sqrt (R*T))) *
              ENNReal.ofReal K * B) := by
  obtain ⟨Γ,κ₀,η,c₀,θ,C₁,C₂,C₃,hΓ,hκ₀,hη,hηcap,hc₀,hθ,h₁,h₂,h₃,H⟩ :=
    finiteWindow_stagedPretrim_le_of_incomingMass P ηmax hηmax
  let c := min c₀ η
  refine ⟨Γ,κ₀,η,c,hΓ,hκ₀,hη,hηcap,lt_min hc₀ hη,?_⟩
  intro κ hκ hκcap
  obtain ⟨C,hC,hStep⟩ := finiteWindow_stagedOrdinaryInputDefect_succ_le_of_groupedPretrim
    κ (κ+η) hκ (by linarith)
  let q := C*(C₁+C₂)
  let k := C*(C₂+C₃)
  have hq : q < ⊤ := ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩)
  have hk : k < ⊤ := ENNReal.mul_lt_top hC (ENNReal.add_lt_top.mpr ⟨h₂,h₃⟩)
  refine ⟨q.toReal,k.toReal,θ,ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,hθ,?_⟩
  intro i g ρ L hL N j u v B D w T R hR hT Δ hρ hj hz he₀ he hSmall hZero hStrong
    ζ V atom hζ hDiv
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  have hρpos : 0 < ρ :=
    (mul_pos (by norm_num : (0 : ℝ) < 16) (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  obtain ⟨hWind,hPlane⟩ := H i g κ ρ L hL N j u v B hκ.le hκcap hρ hj hz hζ hDiv
    he₀ he hSmall hZero hStrong
  let E (a : ℝ) := ENNReal.ofReal (Real.exp (-a*Real.sqrt (R*T)))
  have hE (a b : ℝ) (hab : a ≤ b) : E b ≤ E a :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hab) (Real.sqrt_nonneg _)))
  have hΔ : Δ < ⊤ := le_add_self.trans_lt he
  have hB : B < ⊤ := le_self_add.trans_lt he
  have hWindFin : _ < ⊤ := hWind.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨h₁,h₂⟩) hΔ,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top h₂ hB)⟩)
  have hPlaneFin := hPlane.trans_lt (ENNReal.mul_lt_top h₃ hB)
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let cut (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let f (p : I) := (cut p).degree
  let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
    (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L) (finiteWindowOrdinaryAsPlaneWords (u j)) p.2
  let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
    (nativePositionShellGeometryPAtRatio w.D j (zAt w g j)) V p.2
  have hTor : nativeJetFamilyMass f T κ (ρ * Real.sqrt (‖ζ⁻¹‖/2)) R R
      (fun p => (cut p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)) tor < ⊤ := by
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let dirs (p : I) := (cut p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let mass := nativeJetFamilyMass (m := 0) f T κ a R R dirs
    have hComparison : mass plane ≤ nativeJetPlaneFamilyMass f (κ+η) a R R dirs plane := by
      unfold mass nativeJetFamilyMass nativeJetPlaneFamilyMass
      refine ENNReal.tsum_le_tsum fun p => ?_
      let : Nonempty (Slots (f p) 0) := ⟨.inl ⟨0,(cut p).degree_pos⟩⟩
      exact mul_le_mul' le_rfl (lintegral_mono fun x =>
        (referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • x)).trans
          (referencePlanar_steinerWeight_mono_parameter (κ+η) κ (by linarith) (R • x)))
    have h : mass tor ≤ mass (tor-plane) + mass plane := by
      simpa only [mass, nativeJetFamilyMass, Pi.sub_apply, Pi.zero_apply, sub_zero] using
        nativeJetFamilyMass_sub_le (m := 0) f T κ a R R dirs tor plane 0
    exact h.trans_lt (ENNReal.add_lt_top.mpr ⟨hWindFin,hComparison.trans_lt hPlaneFin⟩)
  refine ⟨(stagedOrdinaryAuxiliaryStep_exists_of_weightedPretrim w g L hL j κ ρ hκ hρpos (u j) hζ hTor).2,?_⟩
  intro hU hV
  unfold StagedOrdinaryAuxiliaryStep at hU
  unfold StagedOrdinaryGroupedPlaneStep at hV
  have h := hStep w g ρ hρpos j u v hU hV hζ hWindFin hPlaneFin
  rw [ENNReal.ofReal_toReal hq.ne, ENNReal.ofReal_toReal hk.ne]
  refine h.trans ?_
  have hRate : (κ+η)-κ = η := by ring
  rw [hRate]
  refine (mul_le_mul' le_rfl (add_le_add hWind (mul_le_mul' le_rfl hPlane))).trans ?_
  change C*((C₁+C₂)*Δ + E c₀*(C₂*B) + E η*(C₃*B)) ≤ q*Δ + E c*k*B
  refine (mul_le_mul' le_rfl (add_le_add
    (add_le_add le_rfl (mul_le_mul' (hE c c₀ (min_le_left ..)) le_rfl))
    (mul_le_mul' (hE c η (min_le_right ..)) le_rfl))).trans_eq ?_
  dsimp only [q,k]
  simp only [mul_add, add_mul]
  ac_rfl

/-- A supplied signed torus step inherits the guarded winding estimate. -/
theorem finiteWindow_stagedOrdinaryWinding_guard_of_planeMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ Γ κ₀ η c : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ Q K : ℝ, ∃ θ : ℝ≥0∞, 0 ≤ Q ∧ 0 ≤ K ∧ θ < ⊤ ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g ρ L : ℝ)
          (hL : 0 < L) (N j : ℕ) (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0) (B : ℝ≥0∞),
          let D := packet7C3SelectedChart P i
          let w : Window := ⟨D,L,hL,N⟩
          let T := packet7InitialRadius D/2*w.L
          let R := stagedScale j
          let hR := stagedScale_pos j
          let hT := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
          letI : Fact (0 < T) := ⟨hT⟩
          letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
          let Δ := stagedOrdinaryInputDefect w κ ρ u v j
          16*Real.sqrt Γ ≤ ρ → j < jointStop w → ‖zAt w g j‖ < 1/4 →
          (B+Δ) ≠ 0 → B+Δ < ⊤ → θ*(6*(B+Δ)) ≤ (2 : ℝ≥0∞)⁻¹ →
          (∀ q, q.1 = 0 → v j q = 0) →
          nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) (κ+η) ρ R R
            (fun q => selectedPlaneDirections ∘ q.2.1) (v j) ≤ B →
          let ζ := 1 + zAt w g (j+1)
          let I := Σ r, FiniteWindowGroupedCutIndex r
          let cut (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
          let f (p : I) := (cut p).degree
          let trim (p : I) := (cut p).trim
            (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
          let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
            (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L) (finiteWindowOrdinaryAsPlaneWords (u j)) p.2
          let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
            (nativePositionShellGeometryPAtRatio w.D j (zAt w g j)) (finiteWindowOrdinaryAsPlaneWords (v j)) p.2
          let labels := nativePositionLocalWordLabels
          let G := nativePositionTrimGeometryT T R hR
          let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
          let degree : S → ℕ := Sum.elim (fun p => f p.1) (labels.degree 0)
          let colors : ∀ p : S, Fin (degree p) → Bool × Bool
            | .inl p => (cut p.1).colors
            | .inr p => labels.colors 0 p
          let d : ∀ p : S, Fin (degree p) → List (Fin 2)
            | .inl p => (trim p.1).directions p.2
            | .inr p => labels.directions 0 p
          let row (H : NativePositionTrimGeometry) (Y : ∀ p, VM (f p) 0) : ∀ p : S, VM (degree p) 0
            | .inl p => nativePositionTrimFamily trim H ζ Y p
            | .inr l => VectorMeasure.dirac 0
              ((∑' p, nativePositionContactAmplitude (trim p) H (cut p).colors ζ (Y p) l) -
                finiteWindowKineticContacts (zAt w g (j+1)) 0 l)
          let hd : ∀ (p : S) (l : Fin (degree p)), (d p l).length ≤ 2 := fun p l => by
            rcases p with ⟨p,t⟩ | p
            · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
                ((p.2.1 ((cut p).pick (.inr (.inr k))).1).2 ((cut p).pick (.inr (.inr k))).2)) t l
            · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
          let tag (p : S) : SectorWord 0 :=
            ⟨degree p, (fun l => (colors p l, receiverJet (d p l) (hd p l))), Fin.elim0⟩
          let read (H : NativePositionTrimGeometry) (Y : ∀ p, VM (f p) 0)
              (q : SectorWord 0) (E : Set (Pos q.1 0)) (p : tag ⁻¹' {q}) :=
            (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
              (show tag p.val = q from p.property)) (row H Y p.val)) E
          (∀ q E, MeasurableSet E → HasSum (read G tor q E) (u (j+1) q E)) →
          (∀ q E, MeasurableSet E → HasSum (read nativePositionTrimGeometryP plane q E) (v (j+1) q E)) →
          ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 →
          stagedOrdinaryInputDefect w κ ρ u v (j+1) ≤
            ENNReal.ofReal Q * Δ + ENNReal.ofReal (Real.exp (-c * Real.sqrt (R*T))) *
              ENNReal.ofReal K * B := by
  obtain ⟨Γ,κ₀,η,c,hΓ,hκ₀,hη,hηcap,hc,H⟩ :=
    finiteWindow_stagedOrdinaryWinding_and_torusFibre_of_planeMass P ηmax hηmax
  refine ⟨Γ,κ₀,η,c,hΓ,hκ₀,hη,hηcap,hc,?_⟩
  intro κ hκ hκcap
  obtain ⟨Q,K,θ,hQ,hK,hθ,H⟩ := H κ hκ hκcap
  refine ⟨Q,K,θ,hQ,hK,hθ,?_⟩
  intro i g ρ L hL N j u v B D w T R hR hT Δ hρ hj hz he₀ he hSmall hZero hStrong
    ζ I cut f trim tor plane labels G S degree colors d row hd tag read hU hV hζ hDiv
  exact (H i g ρ L hL N j u v B hρ hj hz he₀ he hSmall hZero hStrong hζ hDiv).2 hU hV

/-- On one coupling disc, the previously accumulated defect leaves room
for the next cut price. The forcing amplitude may be chosen once from
the plane budget and the seed price. -/
theorem stagedOrdinaryWindingStep_of_smallPlaneBudget
    (Q c K A B : ℝ) (hQ : 0 ≤ Q) (hc : 0 < c) (hK : 0 ≤ K) (hA : 0 < A)
    (hB : 0 ≤ B) (hAmplitude : K*A ≤ B) (θ : ℝ≥0∞) (hθ : θ < ⊤) :
    ∃ d > 0, ∃ C > 0,
      ∀ (w : Window) (g κ ρ : ℝ) (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0),
        0 < |g| → |g| < d →
        let defect := stagedOrdinaryInputDefect w κ ρ u v
        let b := ENNReal.ofReal (A*|g|)
        StagedOrdinarySeedWinding w g κ ρ B c u v →
        (∀ j, j+1 < jointStop w →
          b+defect j ≠ 0 → b+defect j < ⊤ → θ*(6*(b+defect j)) ≤ (2 : ℝ≥0∞)⁻¹ →
          defect (j+1) ≤ ENNReal.ofReal Q * defect j +
            ENNReal.ofReal (Real.exp (-c * Real.sqrt
              (stagedScale j * (packet7InitialRadius w.D/2*w.L)))) * ENNReal.ofReal K * b) →
        StagedOrdinaryWindingStep w g κ ρ B Q c u v ∧
          (∑ j ∈ Finset.range (jointStop w), defect j) ≤ ENNReal.ofReal (C*B*|g|) := by
  obtain ⟨C,hC,hPropagate⟩ := stagedOrdinaryWindingStep_and_sum_of_guarded Q c hQ hc
  let H := 6*θ.toReal*(A+C*B)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let d := 1/(2*(1+H))
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨d,hd,C,hC,?_⟩
  intro w g κ ρ u v hg₀ hg defect b hSeed hStep
  apply hPropagate w g κ ρ B hB u v hSeed
  intro j hj hjDefect
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hA hg₀)).ne'
  have he : b+defect j ≤ ENNReal.ofReal ((A+C*B)*|g|) := by
    refine (add_le_add le_rfl hjDefect).trans_eq ?_
    dsimp only [b]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hNum : |g| * (2*(1+H)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hg.le
  have hHd : H * |g| ≤ 1/2 := by nlinarith only [hNum,hg₀]
  have hHalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hSmall : θ*(6*ENNReal.ofReal ((A+C*B)*|g|)) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_toReal hθ.ne, ← ENNReal.ofReal_ofNat 6,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      hHalf]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = H*|g| := by dsimp only [H]; ring
      _ ≤ _ := hHd
  refine (hStep j hj (ne_of_gt ((pos_iff_ne_zero.mpr hb).trans_le le_self_add))
    (he.trans_lt ENNReal.ofReal_lt_top)
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl he)).trans hSmall)).trans ?_
  apply add_le_add le_rfl
  dsimp only [b]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [show Real.exp (-c * Real.sqrt (stagedScale j * (packet7InitialRadius w.D/2*w.L))) *
      K * (A*|g|) = (K*A)*|g| *
        Real.exp (-c * Real.sqrt (stagedScale j * (packet7InitialRadius w.D/2*w.L))) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAmplitude hg₀.le) (Real.exp_pos _).le

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
