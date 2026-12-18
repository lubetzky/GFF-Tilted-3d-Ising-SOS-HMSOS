-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedWinding
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreDefect
import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryMask

/-! # Signed comparison at the seed of the auxiliary induction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- On the aligned seed fibres, the weighted difference tends to zero
at a free evaluation period. The limiting seed retains the bare lift and
incoming kinetic ratio of the same physical window. -/
theorem finiteWindowAuxiliaryGroupedSeed_tendsto_of_signedFibres (D : AdaptedInfraredCutoffData) :
    ∃ κ₀ > 0, ∀ (w : Window), (packet7C3Parameters w.D).chi = (packet7C3Parameters D).chi →
      ∀ (g κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
      ∀ (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
        let Side := {B : ℝ // 0 < B}
        let l : Filter Side := comap Subtype.val atTop
        let T (B : Side) := packet7InitialRadius w.D/2*B.val
        let z := zAt w g 0
        let X (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
          (lift w (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map
            (fun x => (packet7InitialRadius w.D/2) • x)
        let V := auxiliaryCompensatedPlaneSeed w.D g z X
        let p := auxiliaryCompensatedSectorWord
        let read (q : SectorWord 0) (Y : ∀ a, VM (auxiliaryCompensatedDegree a) 0)
            (F : Set (Pos q.1 0)) (a : p ⁻¹' {q}) :=
          (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) a.property) (Y a.val)) F
        (∀ᶠ B in l, ∀ q F, MeasurableSet F →
          HasSum (read q (auxiliaryCompensatedMeasure w g (T B) z) F) (u B.val q F)) →
        (∀ q F, MeasurableSet F → HasSum (read q V F) (v q F)) →
        Tendsto (fun B : Side =>
          letI : Fact (0 < (1 : ℝ)*T B) := ⟨by
            simpa only [one_mul] using mul_pos (packet7InitialRadius_half_pos w.D) B.property⟩
          nativeJetFamilyMass (fun q : SectorWord 0 => q.1) (T B) κ ρ 1 1
            (fun q => selectedPlaneDirections ∘ q.2.1) (u B.val-v)) l (𝓝 0) := by
  obtain ⟨κ₀,C,c,hκ₀,hC,hc,H⟩ := finiteWindow_auxiliaryCompensatedSeed_planeMass_le_winding D
  refine ⟨κ₀,hκ₀,?_⟩
  intro w hχ g κ ρ hκ hκcap hρ u v Side l T z X V p read hU hV
  have hT (B : Side) : 0 < T B := mul_pos (packet7InitialRadius_half_pos w.D) B.property
  have hPos (j : AuxiliaryCompensatedWord) : 0 < (p j).1 := by
    cases j <;> simp [p, auxiliaryCompensatedSectorWord, auxiliaryCompensatedDegree]
  let rate (B : Side) := ENNReal.ofReal (C*Real.exp (-c*Real.sqrt (T B/2)))
  let K := 2 * ENNReal.ofReal (ρ^2) * ‖(-(1+z)⁻¹)*z‖ₑ
  have hVal : Tendsto (fun B : Side => (B : ℝ)) l atTop := tendsto_comap
  have hTop : Tendsto T l atTop := hVal.const_mul_atTop (packet7InitialRadius_half_pos w.D)
  have hScale : Tendsto (fun B => T B/2) l atTop := by
    refine (hTop.const_mul_atTop (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).congr' ?_
    exact Eventually.of_forall (fun B => by simp only [div_eq_mul_inv, mul_comm])
  have hRate : Tendsto rate l (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp hScale).const_mul_atTop hc)
    have h' := h.const_mul C
    rw [mul_zero] at h'
    simpa only [rate, Function.comp_def, neg_mul, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h'
  have hK : K ≠ ⊤ := by dsimp only [K]; finiteness
  have hUpper := ENNReal.Tendsto.const_mul (a := K) hRate (Or.inr hK)
  rw [mul_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hU] with B hRows
  let : Fact (0 < (1 : ℝ)*T B) := ⟨by simpa only [one_mul] using hT B⟩
  let : Fact (0 < T B) := ⟨hT B⟩
  let U := auxiliaryCompensatedMeasure w g (T B) z
  let dirs (j : AuxiliaryCompensatedWord) := selectedPlaneDirections ∘ (p j).2.1
  refine (finiteWindowPreparedFibreMass_sub_le_of_gradedRows (m := 0) (T B) κ ρ 1 1
    hκ hρ one_pos p hPos dirs U V (fun _ => rfl) (u B.val) v hRows hV).trans ?_
  refine (ENNReal.tsum_le_tsum fun j => ?_).trans ((H w (T B) (hT B) hχ g ρ z).trans_eq (by
    dsimp only [K,rate]
    rw [mul_assoc (2 * ENNReal.ofReal (ρ^2))]))
  let : Nonempty (Slots (p j).1 0) := ⟨.inl ⟨0,hPos j⟩⟩
  simp only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, one_mul, div_one, one_smul]
  exact mul_le_mul' le_rfl (lintegral_mono fun x =>
    (referencePlanar_torusSteinerWeight_le_planar (T B) κ hκ x).trans
      (referencePlanar_steinerWeight_mono_parameter κ₀ κ hκcap x))

/-- The calibrated seed at a free evaluation period supplies a masked
prepared read on the very same grouping that carries the signed spatial
comparison. A single absolute seed price pays for both uses. -/
theorem finiteWindowAuxiliaryGroupedSeed_prepared_of_compensatedPrice
    (w : Window) (g κ ρ B : ℝ) (hL : 1 ≤ w.L) (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ)
    (hB : 0 < B) (E : AuxiliaryCompensatedWord → ℝ≥0∞) (hE : (∑' p, E p) < ⊤) :
    let c := packet7InitialRadius w.D
    let T := c/2*B
    let z := zAt w g 0
    let S : {L : ℝ // 0 < L} := ⟨B,hB⟩
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
    let U := auxiliaryCompensatedMeasure w g T z
    let Q := nativeReceivingLowModeProjection c B 0
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c B z (ordinary w g 0 B)
    (∀ p, ENNReal.ofReal (ρ^auxiliaryCompensatedDegree p) *
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U p).variation) ≤ E p) →
    ∃ u : ∀ q : SectorWord 0, VM q.1 0,
      (∀ q F, MeasurableSet F → HasSum
        (fun p : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
          (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (U p.val)) F) (u q F)) ∧
      (∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k (Q
        (finiteWindowTransferWord ⟨w.D,S.val,S.property,w.M⟩ (Prod.fst ∘ p.2)
          (selectedPlaneDirections ∘ p.2) Fin.elim0 (u ⟨p.1.val,p.2,Fin.elim0⟩))))
        ((basis _).coord k (Q X))) := by
  intro c T z S U Q X hPrice
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hB⟩
  let weight (f : ℕ) (x : Pos f 0) :=
    if 0 < f then ENNReal.ofReal (ρ^f) * referenceUV_torusSteinerWeight T κ x else 1
  have hWeight (f : ℕ) (x : Pos f 0) : 1 ≤ weight f x := by
    unfold weight
    split_ifs with hf
    · let : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
      rw [← one_mul (1 : ℝ≥0∞)]
      exact mul_le_mul' (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ))
        (referenceUV_torusSteinerWeight_one_le T κ hκ x)
    · exact le_rfl
  have hPos (p : AuxiliaryCompensatedWord) : 0 < auxiliaryCompensatedDegree p := by
    cases p <;> simp [auxiliaryCompensatedDegree]
  have hRow (p : AuxiliaryCompensatedWord) :
      (∫⁻ x, weight (auxiliaryCompensatedDegree p) x ∂(U p).variation) ≤ E p := by
    simpa only [weight, ite_eq_left (hPos p), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using hPrice p
  obtain ⟨V,hV⟩ := finiteWindowCalibratedOrdinaryWords_of_seedMass U weight hWeight E hE.ne hRow
  let u (q : SectorWord 0) := V q.1 0 q.2.1 q.2.2
  refine ⟨u,fun q => (hV q).2,?_⟩
  exact finiteWindowCalibratedOrdinaryMask_of_seedMass w hL g S κ ρ hκ hρ V
    ((ENNReal.tsum_le_tsum hPrice).trans_lt hE) (fun q => (hV q).2)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
