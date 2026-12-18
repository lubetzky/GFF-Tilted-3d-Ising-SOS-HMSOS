-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryBareIteratedPeriod
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCompensation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import all TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients

/-! # Fixed-period removal of the cutoff for compensated kinetic tuples -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The cutoff-limiting compensated word on the same auxiliary carrier.
The ordinary part is the signed lift after cutoff removal; the kinetic
part is the pinned subtraction evaluated at the cutoff-limiting ratio. -/
@[expose] noncomputable def auxiliaryCompensatedLimitMeasure
    (D : AdaptedInfraredCutoffData) (g T : ℝ) (z : ℂ)
    (V : ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0)
    (p : AuxiliaryCompensatedWord) : VM (auxiliaryCompensatedDegree p) 0 :=
  match p with
  | .inl p => auxiliaryPositiveBareWordFactor D g z p.1 p.2.1 p.2.2 • V p.1 p.2.1 p.2.2
  | .inr v =>
    let s := packet7InitialRadius D/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
    (-(1+z)⁻¹) • nativeCenteredC3KineticCoefficient Q s T 0 z a v

/-- On a sufficiently large fixed physical period, removal of the UV
cutoff converges for every compensated tuple, at every auxiliary period.
The same limiting bare measures and incoming ratio serve all arities. -/
theorem finiteWindow_auxiliaryCompensatedTuple_cutoff_tendsto
    (D : AdaptedInfraredCutoffData) {L : ℝ}
    (hL : 1 ≤ L) (hSize : 1 ≤ (packet7InitialRadius D/2)*L) (g : ℝ)
    (z : ℂ) (hz : ‖z‖ < 1/2)
    (hZ : Tendsto (fun N : ℕ => zAt ⟨D,L,zero_lt_one.trans_le hL,N⟩ g 0)
      atTop (𝓝 z)) :
    ∃ V : ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0,
      (∀ k p β κ, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V k p β).variation) < ⊤) ∧
      ∀ (B : {B : ℝ // 0 < B}) (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord),
        let c := packet7InitialRadius D
        let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
        let T := c/2*B.val
        let Z (N : ℕ) := zAt (w N) g 0
        let β k := auxiliaryCompensatedColors (p k)
        Tendsto (fun N => selectedAuxiliaryBareWordKineticRead D B (Z N) β
          (fun k => auxiliaryCompensatedMeasure (w N) g T (Z N) (p k))) atTop
          (𝓝 (selectedAuxiliaryBareWordKineticRead D B z β
            (fun k => auxiliaryCompensatedLimitMeasure D g T z V (p k)))) := by
  classical
  let c := packet7InitialRadius D
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt ((c/2)^3*Q.sqrtDisc) : ℂ)⁻¹
  let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
  let Z (N : ℕ) := zAt (w N) g 0
  let o (k : ℕ) : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
  let X (k p : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) (N : ℕ) :=
    (lift (w N) (p+1) Fin.elim0 β (o k)).plane.map (fun x => (c/2) • x)
  choose V₀ hMass hCut using fun (k p : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) =>
    finiteWindow_ordinaryLift_cutoff_tendsto_with_planarMass D hL hSize (p+1) (2*(k+1))
      (Nat.succ_pos _) (by omega) (even_two_mul _) β (o k)
  let V k p β := (V₀ k p β).map (fun x => (c/2) • x)
  have hV k p β κ : (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V k p β).variation) < ⊤ := by
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) (measurable_const_smul _)]
    exact hMass k p β κ (c/2)
  refine ⟨V,hV,?_⟩
  intro B r p c' w' T Z' β
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
  have hζ : 1 + z ≠ 0 := by
    intro he
    have h := congrArg norm (eq_neg_of_add_eq_zero_right he)
    simp only [norm_neg, norm_one] at h
    linarith
  let read {f : ℕ} (β : Fin f → Bool × Bool) (U : VM f 0) :=
    nativeSuccessorPairedJetWord c B.val T a β (fun _ => []) U
  have hWord (q : AuxiliaryCompensatedWord) (u : Finset (Fin (4*irDim c B.val))) :
      Tendsto (fun N => (basis _).coord u (read (auxiliaryCompensatedColors q)
        (auxiliaryCompensatedMeasure (w N) g T (Z N) q))) atTop
        (𝓝 ((basis _).coord u (read (auxiliaryCompensatedColors q)
          (auxiliaryCompensatedLimitMeasure D g T z V q)))) := by
    cases q with
    | inl q =>
      obtain ⟨k,n,α⟩ := q
      let : Nonempty (Slots (2*(k+1)) 0) := ⟨o k⟩
      have hweight (x : Pos (2*(k+1)) 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • x) = 1 := by
        simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, referenceUV_steinerWeight]
      have hFin (N : ℕ) : IsFiniteMeasure (X k n α N).variation := by
        have h := finiteWindowLift_planarSteinerMass_lt_top (w N) (n+1) hL
          (even_two_mul _) 0 0 Fin.elim0 α (o k)
        simp only [hweight, lintegral_one] at h
        let : IsFiniteMeasure (lift (w N) (n+1) Fin.elim0 α (o k)).plane.variation := ⟨h⟩
        exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
      letI : IsFiniteMeasure (V₀ k n α).variation := ⟨by
        simpa only [hweight,lintegral_one] using hMass k n α 0 0⟩
      letI : IsFiniteMeasure (V k n α).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
      have hDist : Tendsto (fun N => VectorMeasure.etvDist (X k n α N) (V k n α)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCut k n α) (fun _ => zero_le)
          (fun _ => etvDist_map_le_of_measurable _ (measurable_const_smul _) _ _)
      have hBare := bareWord_coord_tendsto_of_etvDist c B.val T a α u (X k n α)
        (V k n α) hFin hDist
      have hFact : Tendsto (fun N => auxiliaryPositiveBareWordFactor D g (Z N) k n α)
          atTop (𝓝 (auxiliaryPositiveBareWordFactor D g z k n α)) := by
        unfold auxiliaryPositiveBareWordFactor
        exact (tendsto_const_nhds.mul (((tendsto_const_nhds.add hZ).inv₀ hζ).pow _)).mul
          tendsto_const_nhds
      have hRow (N : ℕ) := @auxiliaryEvenWord_smul _ (even_two_mul (k+1)) c B.val T _
        a (auxiliaryPositiveBareWordFactor D g (Z N) k n α) α (X k n α N) (hFin N)
      change Tendsto (fun N => (basis _).coord u (read α
        (auxiliaryPositiveBareWordFactor D g (Z N) k n α • X k n α N))) atTop
        (𝓝 ((basis _).coord u (read α (auxiliaryPositiveBareWordFactor D g z k n α • V k n α))))
      simpa only [read, hRow,
        auxiliaryEvenWord_smul (even_two_mul (k+1)) c B.val T a
          (auxiliaryPositiveBareWordFactor D g z k n α) α (V k n α), map_smul, smul_eq_mul]
        using hFact.mul hBare
    | inr v =>
      let M := nativeCenteredC3KineticCoefficient Q (c/2) T 0 1 a v
      let α : Fin 2 → Bool × Bool := fun l => (decide (v = 1), l = 0)
      letI : IsFiniteMeasure M.variation := pinnedKineticCoefficient_finite _ _ _
      have hEq (t : ℂ) : (-(1+t)⁻¹) • nativeCenteredC3KineticCoefficient Q (c/2) T 0 t a v =
          ((-(1+t)⁻¹) * t) • M := by
        rw [centeredC3KineticCoefficient_linear, smul_smul]
      have hC := (((tendsto_const_nhds.add hZ).inv₀ hζ).neg.mul hZ).mul_const
        ((basis _).coord u (read α M))
      change Tendsto (fun N => (basis _).coord u (read α
        ((-(1+Z N)⁻¹) • nativeCenteredC3KineticCoefficient Q (c/2) T 0 (Z N) a v)))
        atTop (𝓝 ((basis _).coord u (read α
          ((-(1+z)⁻¹) • nativeCenteredC3KineticCoefficient Q (c/2) T 0 z a v))))
      simp only [hEq, read, auxiliaryEvenWord_smul even_two, map_smul, smul_eq_mul]
      exact hC
  have h := kineticCumulant_tendsto_of_coords Q c B.val Z z hz hZ
    (fun N k => read (β k) (auxiliaryCompensatedMeasure (w N) g T (Z N) (p k)))
    (fun k => read (β k) (auxiliaryCompensatedLimitMeasure D g T z V (p k)))
    (fun k u => hWord (p k) u)
  simpa only [selectedAuxiliaryBareWordKineticRead, centeredCumulantTest_apply, c, Q, a, read,
    c', w', T, Z', Z, w] using h.const_mul (((r+1).factorial : ℂ)⁻¹)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
