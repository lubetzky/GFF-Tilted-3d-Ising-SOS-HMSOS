-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinNativeStepMass
public import TiltedIsing.Impl.Reference.LabelledComparisonNorm

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A positive-field word in the earlier-join track, with its ordered
occurrences and its signed positioned coefficient. -/
structure NativeEarlierJoinWord (m : ℕ) where
  degree : ℕ
  colors : Fin degree → Bool × Bool
  dirs : Fin degree → List (Fin 2)
  even : Even degree
  positive : 0 < degree
  dirs_length : ∀ l, (dirs l).length ≤ 2
  measure : VM degree m

/-- The rooted tuple places the already joined word before the ordinary words. -/
def earlierJoinWords {I : Type} (a : NativeEarlierJoinWord 2)
    (ordinary : I → NativeEarlierJoinWord 0) {n : ℕ} (p : Fin n → I) :
    ∀ k : Fin (n+1), NativeEarlierJoinWord (Fin.cases 2 (fun _ => 0) k) := by
  let degree : Fin (n+1) → ℕ := Fin.cases a.degree (fun k => (ordinary (p k)).degree)
  let src : Fin (n+1) → ℕ := Fin.cases 2 (fun _ => 0)
  let colors := Fin.cases (motive := fun k => Fin (degree k) → Bool × Bool)
    (by simpa only [degree, Fin.cases_zero] using a.colors)
    (fun k => by simpa only [degree, Fin.cases_succ] using (ordinary (p k)).colors)
  let dirs := Fin.cases (motive := fun k => Fin (degree k) → List (Fin 2))
    (by simpa only [degree, Fin.cases_zero] using a.dirs)
    (fun k => by simpa only [degree, Fin.cases_succ] using (ordinary (p k)).dirs)
  let measures := Fin.cases (motive := fun k => VM (degree k) (src k))
    (by simpa only [degree, src, Fin.cases_zero] using a.measure)
    (fun k => by simpa only [degree, src, Fin.cases_succ] using (ordinary (p k)).measure)
  have even (k) : Even (degree k) := by
    refine Fin.cases ?_ (fun l => ?_) k
    · exact a.even
    · exact (ordinary (p l)).even
  have positive (k) : 0 < degree k := by
    refine Fin.cases ?_ (fun l => ?_) k
    · exact a.positive
    · exact (ordinary (p l)).positive
  have hDirs (k) : ∀ l, (dirs k l).length ≤ 2 := by
    refine Fin.cases ?_ (fun l => ?_) k
    · exact a.dirs_length
    · exact (ordinary (p l)).dirs_length
  exact fun k => ⟨degree k, colors k, dirs k, even k, positive k, hDirs k, measures k⟩

/-- A connected child keeps both source slots of its divided incoming root. -/
noncomputable def earlierJoinConnectedWord {I : Type} (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (j : ℕ) (a : NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0)
    {n : ℕ} (p : Fin n → I)
    (K : NativePositionRetainedSubset
      (fun k => (earlierJoinWords a ordinary p k).degree)
      (fun k => (earlierJoinWords a ordinary p k).colors)) : NativeEarlierJoinWord 2 :=
  let words := earlierJoinWords a ordinary p
  let divided := earlierJoinWords
    { a with measure := (nativeDivisor D g j)⁻¹^(a.degree/2) • a.measure } ordinary p
  ⟨K.degree, K.colors, K.directions (fun k => (words k).dirs), K.degree_even, K.degree_pos,
    fun l => (words _).dirs_length _, K.coefficient (nativePositionShellGeometryT D g j L) 0
      (fun k => (words k).dirs) (twoSourceTransferRootSlots n)
      (fun k => (divided k).measure)
      (fun _ => 1) 1⟩

/-- The carry, proper unary and positive ordinary branches from one word. -/
def earlierJoinChildren {I : Type} (ordinary : I → NativeEarlierJoinWord 0)
    (a : NativeEarlierJoinWord 2) : Type :=
  (Unit ⊕ NativePositionProperUnarySubset a.colors) ⊕
    (Σ n : ℕ, Σ p : Fin (n+1) → I,
      NativePositionRetainedSubset
        (fun k => (earlierJoinWords a ordinary p k).degree)
        (fun k => (earlierJoinWords a ordinary p k).colors))

/-- The signed coefficient and occurrence labels indexed by a branch. -/
noncomputable def earlierJoinChild {I : Type} (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (j : ℕ) (ordinary : I → NativeEarlierJoinWord 0)
    (a : NativeEarlierJoinWord 2) : earlierJoinChildren ordinary a → NativeEarlierJoinWord 2
  | .inl (.inl _) => { a with measure := (nativeDivisor D g j)⁻¹^(a.degree/2) • a.measure }
  | .inl (.inr K) =>
    ⟨K.val.degree, K.val.colors, K.val.directions (fun _ => a.dirs), K.val.degree_even,
      K.val.degree_pos, fun _ => a.dirs_length _, K.val.coefficient
        (nativePositionShellGeometryT D g j L) 0 (fun _ => a.dirs) (fun l => ⟨0,l⟩)
        (fun _ => (nativeDivisor D g j)⁻¹^(a.degree/2) • a.measure) (fun _ => 1) 1⟩
  | .inr ⟨_, p, K⟩ => earlierJoinConnectedWord D g L j a ordinary p K

/-- Starting at its birth shell, preserve every carry, proper unary branch
and connected ordinary tuple at each later step. -/
noncomputable def nativeEarlierJoinTrack {H : Type} (birth : H → NativeEarlierJoinWord 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (start : ℕ)
    {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0) :
    ℕ → Σ J : Type, J → NativeEarlierJoinWord 2
  | 0 => ⟨H, birth⟩
  | n+1 =>
    let prev := nativeEarlierJoinTrack birth D g L start ordinary n
    ⟨Σ i : prev.1, earlierJoinChildren (ordinary (start+n)) (prev.2 i),
      fun p => earlierJoinChild D g L (start+n) (ordinary (start+n)) (prev.2 p.1) p.2⟩

/-- Total weighted coefficient mass of a labelled family of native words. -/
noncomputable def nativeEarlierJoinFamilyMass {H : Type} {m : ℕ} (a : H → NativeEarlierJoinWord m)
    (T κ ρ R : ℝ) : ℝ≥0∞ :=
  nativeJetFamilyMassAt (fun h => (a h).degree) T κ ρ R R
    (fun h => (a h).dirs) (fun h => (a h).measure)

private theorem earlierJoinMass_lt_top_weight {m : ℕ} (a : NativeEarlierJoinWord m)
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hR : 0 < R) (hρ : 0 < ρ)
    (h : nativeJetMass T κ ρ R R a.dirs a.measure < ⊤) :
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂a.measure.variation) < ⊤ := by
  apply ENNReal.lt_top_of_mul_ne_top_right h.ne
  apply ENNReal.ofReal_ne_zero_iff.mpr
  positivity

/-- A finite birth family propagates with a factor of (9/16) per shell.
The ordinary activity and receiving side conditions are checked on the
same track and only at shells before the stop. -/
theorem selectedNativeEarlierJoinTrack_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      ∀ (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 100 * Real.sqrt Γ ≤ ρ →
      ∀ {H : Type} (birth : H → NativeEarlierJoinWord 2) (start lag : ℕ)
        {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0) (e : ℝ≥0∞),
        nativeEarlierJoinFamilyMass birth T κ ρ (R start) < ⊤ →
        ENNReal.ofReal θ * e ≤ ENNReal.ofReal (1/4096 : ℝ) →
        (∀ n < lag, let j := start+n
          ‖nativeStepRatio D g j‖ ≤ 1/201 ∧ 1 ≤ R j*L ∧
          nativeEarlierJoinFamilyMass (ordinary j) T κ ρ (R j) ≤ e) →
        nativeEarlierJoinFamilyMass (nativeEarlierJoinTrack birth D g L start ordinary lag).2
            T κ ρ (R (start+lag)) ≤
          ENNReal.ofReal (9/16 : ℝ)^lag * nativeEarlierJoinFamilyMass birth T κ ρ (R start) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedFiniteWindowTwoSourceNativeStep_mass_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g L hL D T R κ ρ hκ hCap hρΓ H birth start lag I ordinary e hBirth hSmall hGuards
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  have hR (j : ℕ) : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two j)
  have hρ : 0 < ρ := (mul_pos (by norm_num)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have he : e < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    (hSmall.trans_lt ENNReal.ofReal_lt_top).ne (ENNReal.ofReal_pos.mpr hθ).ne'
  induction lag with
  | zero =>
    simp only [nativeEarlierJoinTrack, Nat.add_zero, pow_zero, one_mul, le_refl]
  | succ n ih =>
    let j := start+n
    let prev := nativeEarlierJoinTrack birth D g L start ordinary n
    let q := ENNReal.ofReal (9/16 : ℝ)
    have hPrev := ih (fun l hl => hGuards l hl.step)
    change nativeEarlierJoinFamilyMass prev.2 T κ ρ (R j) ≤ q^n *
      nativeEarlierJoinFamilyMass birth T κ ρ (R start) at hPrev
    letI : Fact (0 < R j*T) := ⟨mul_pos (hR j) Fact.out⟩
    letI : Fact (0 < (R j/2)*T) := ⟨mul_pos (half_pos (hR j)) Fact.out⟩
    obtain ⟨hz, hSide, hOrd⟩ := hGuards n n.lt_succ_self
    rw [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt,
      dite_eq_left (Fact.out : 0 < R j*T)] at hPrev hOrd
    have hOrdVar (v : I j) := earlierJoinMass_lt_top_weight (ordinary j v) T κ ρ (R j) (hR j) hρ
      ((ENNReal.le_tsum v).trans_lt (hOrd.trans_lt he))
    have hNextRadius : R (start+(n+1)) = R j/2 := by
      dsimp only [R, j]
      rw [← Nat.add_assoc, pow_succ, mul_inv_rev, div_eq_mul_inv, mul_comm]
    rw [nativeEarlierJoinTrack, hNextRadius, nativeEarlierJoinFamilyMass,
      nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (R j/2)*T)]
    unfold nativeJetFamilyMass
    rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum
      (g := fun a : prev.1 =>
        q * nativeJetMass T κ ρ (R j) (R j) (prev.2 a).dirs (prev.2 a).measure) ?_).trans ?_
    · intro a
      let w := prev.2 a
      have hVar := earlierJoinMass_lt_top_weight w T κ ρ (R j) (hR j) hρ
        ((ENNReal.le_tsum a).trans_lt (hPrev.trans_lt
          (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hBirth)))
      have h := hStep i g j L hL hz hSide κ ρ hκ hCap hρΓ
        w.colors w.dirs w.measure w.even w.positive w.dirs_length hVar
        (fun v => (ordinary j v).degree) (fun v => (ordinary j v).colors)
        (fun v => (ordinary j v).dirs) (fun v => (ordinary j v).measure)
        (fun v => (ordinary j v).positive) (fun v => (ordinary j v).dirs_length) hOrdVar
        e hOrd hSmall
      change (∑' k : earlierJoinChildren (ordinary j) w,
        nativeJetMass T κ ρ (R j/2) (R j/2) (earlierJoinChild D g L j (ordinary j) w k).dirs
          (earlierJoinChild D g L j (ordinary j) w k).measure) ≤
        q * nativeJetMass T κ ρ (R j) (R j) w.dirs w.measure
      unfold earlierJoinChildren
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
        Summable.tsum_sum ENNReal.summable ENNReal.summable]
      rw [tsum_fintype, Fintype.sum_unique]
      simp_rw [ENNReal.tsum_sigma']
      exact h
    · rw [ENNReal.tsum_mul_left]
      exact (mul_le_mul' le_rfl hPrev).trans_eq (by rw [pow_succ', mul_assoc])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
