-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardMixedPositionRows
public import TiltedIsing.Impl.RG.WardTwoRootConnectedPrice
public import TiltedIsing.Impl.RG.WardTwoRootScalarTupleBound
import TiltedIsing.Impl.RG.WardTwoRootSeriesBudget
import TiltedIsing.Impl.RG.WardRootedMask
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import all TiltedIsing.Impl.RG.WardRootedUnaryMass
import TiltedIsing.Impl.Reference.NativeColumnCarry
import all TiltedIsing.Impl.Reference.C3WardShellComposition
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.PositionSourceLogReadout
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock

/-- At an active native shell, the fresh merger's positive field and
scalar emission both cost the product of the two rooted input masses,
with constants uniform in the chart member, depth, and period. -/
theorem selectedWardMixed_bounded_of_ordinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let ζ := (nativeDivisor D (g : ℂ) j)⁻¹
        ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/201 →
        ∀ L : ℝ, 1 ≤ R*L →
        let T := c/2*L
        ∀ (hT : 0 < T) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
          (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        let A := (99/100)*ρ
        ρ*Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        ∀ {I : Type} [Countable I] (f : I → ℕ) (hf : ∀ l, Even (f l))
          (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2)),
          (∀ l k, (dirs l k).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) [∀ l, IsFiniteMeasure (U l).variation],
        let C := nativeReceivingCovariance D (g : ℂ) L j
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ)
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D (g : ℂ) j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let e l := ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) * R^(ordinaryJetOrder (dirs l)) / R^2) *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D (g : ℂ) L j ≠ 0 →
        Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute O)) k‖) →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        ∀ x y a b, a < ⊤ → b < ⊤ →
          RootedWardRepresented D L hT κ ρ j x a → RootedWardRepresented D L hT κ ρ j y b →
          let B := 4 * ENNReal.ofReal θ * a * b
          RootedWardRepresented D L hT κ ρ (j+1) (advance D g L j x y 0) B ∧
            ‖scalarPart (read D g L false j x y 0)‖ₑ ≤ B := by
  classical
  obtain ⟨θp, Γp, κp, hθp, hΓp, hκp, hPos⟩ := selectedWardTwoRootConnectedTuple_geometricMass P
  obtain ⟨θs, Γs, κs, hθs, _, hκs, hScalar⟩ := selectedWardTwoRootScalarCumulantTuple_geometricMass P
  let θ := max θp θs
  let Γ := max Γp Γs
  refine ⟨θ, Γ, min κp κs, hθp.trans_le (le_max_left _ _), hΓp.trans (le_max_left _ _),
    lt_min hκp hκs, ?_⟩
  intro i g j D c R ζ hz L hrL T hT _ _ _ κ ρ hκ hcap hρ A hReserve
    I _ f hf β dirs hDirs U _ C V O Q Y e hE hO hW hLog hYs hY x y a b ha hb hx hy B
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hζ := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hz' : ‖nativeStepRatio D (g : ℂ) j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hReserveP : ρ*Real.sqrt (1/2) + 4*Real.sqrt Γp ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γp Γs)) (by norm_num))).trans hReserve
  have hReserveS : 4*Real.sqrt Γs ≤ A :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γp Γs)) (by norm_num)).trans
      (le_add_of_nonneg_left (by positivity))).trans hReserve
  have hq (z : Field D L) : Q (Q z) = Q z := receivingMask_idempotent c L j z
  obtain ⟨hxQ, hxEven⟩ := rootedWardRepresented_mask_even D L hT κ ρ j x a hx
  obtain ⟨hyQ, hyEven⟩ := rootedWardRepresented_mask_even D L hT κ ρ j y b hy
  obtain ⟨_, H, S, hH, hX, hS⟩ := hx
  obtain ⟨_, K, Z, hK, hY', hZ⟩ := hy
  letI : Countable H := hH
  letI : Countable K := hK
  have hScale (u : Finset (Fin (4*irDim c L))) (z : Field D L) :
      (basis _).coord u (Q (rescaleEven ζ z)) = ζ^(u.card/2) * (basis _).coord u (Q z) := by
    rw [show Q (rescaleEven ζ z) = rescaleEven ζ (Q z) from torus_rescale _ _ _, coord_rescaleEven']
  let J := H ⊕ K ⊕ I
  let F : J → ℕ := Sum.elim (fun l => (S l).fields) (Sum.elim (fun l => (Z l).fields) f)
  let m : J → ℕ := Sum.elim (fun l => (S l).sources) (Sum.elim (fun l => (Z l).sources) (fun _ => 0))
  let χ : ∀ l, Fin (F l) → Bool × Bool := fun l =>
    Sum.casesOn (motive := fun l => Fin (F l) → Bool × Bool) l (fun l => (S l).colors)
      (fun l => Sum.casesOn (motive := fun l => Fin (F (.inr l)) → Bool × Bool)
        l (fun l => (Z l).colors) β)
  let ds : ∀ l, Fin (F l) → List (Fin 2) := fun l =>
    Sum.casesOn (motive := fun l => Fin (F l) → List (Fin 2)) l (fun l => (S l).directions)
      (fun l => Sum.casesOn (motive := fun l => Fin (F (.inr l)) → List (Fin 2))
        l (fun l => (Z l).directions) dirs)
  let μ : ∀ l, VectorMeasure (Slots (F l) (m l)) ℂ := fun l =>
    Sum.casesOn (motive := fun l => VectorMeasure (Slots (F l) (m l)) ℂ) l (fun l => (S l).coefficient)
      (fun l => Sum.casesOn (motive := fun l => VectorMeasure (Slots (F (.inr l)) (m (.inr l))) ℂ)
        l (fun l => (Z l).coefficient) U)
  have hF (l : J) : Even (F l) := by
    rcases l with l | (l | l)
    · exact (S l).even
    · exact (Z l).even
    · exact hf l
  have hDs (l : J) (k : Fin (F l)) : (ds l k).length ≤ 2 := by
    rcases l with l | (l | l)
    · exact (S l).directions_le k
    · exact (Z l).directions_le k
    · exact hDirs l k
  haveI (l : J) : IsFiniteMeasure (μ l).variation := by
    rcases l with l | (l | l)
    · exact (S l).finite_variation
    · exact (Z l).finite_variation
    · exact inferInstanceAs (IsFiniteMeasure (U l).variation)
  let I' (n : ℕ) : Fin (n+2) → Type :=
    Fin.cons (α := fun _ => Type) H (Fin.cons (α := fun _ => Type) K (fun _ : Fin n => I))
  let v (n : ℕ) (l : Fin (n+2)) : I' n l → J :=
    Fin.cases (motive := fun l => I' n l → J) Sum.inl
      (Fin.cases (motive := fun l => I' n l.succ → J) (fun k => .inr (.inl k)) (fun _ k => .inr (.inr k))) l
  haveI (n : ℕ) (l : Fin (n+2)) : Countable (I' n l) :=
    Fin.cases (motive := fun l => Countable (I' n l)) hH
      (Fin.cases (motive := fun l => Countable (I' n l.succ)) hK (fun _ => inferInstanceAs (Countable I))) l
  let keep (n : ℕ) (p : ∀ l, I' n l) : Fin 2 → Σ l, Fin (m (v n l (p l))) :=
    ![⟨0, ⟨0,(S (p 0)).hasSource⟩⟩, ⟨1, ⟨0,(Z (p 1)).hasSource⟩⟩]
  let price (l : J) :=
    ENNReal.ofReal (A^(F l) * (Real.sqrt R)^(F l) * R^(ordinaryJetOrder (ds l))) *
      (‖ζ^(F l / 2)‖ₑ * ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(μ l).variation)
  have hPrice (l : J) : price l ≤ rootedJetMass T κ ρ R (ds l) (μ l) := by
    unfold price rootedJetMass
    rw [← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc
      _ = (‖ζ^(F l/2)‖ * A^(F l)) * ((Real.sqrt R)^(F l) * R^(ordinaryJetOrder (ds l))) := by ring
      _ ≤ _ := by
        rw [mul_pow ρ, mul_assoc (ρ^(F l))]
        exact mul_le_mul_of_nonneg_right (rootedUnary_degreeReserve ζ hζ ρ hρ (hF l)) (by positivity)
  let B₁ := fun h : H => price (.inl h)
  let B₂ := fun k : K => price (.inr (.inl k))
  have hB₁ : (∑' h, B₁ h) ≤ a := (ENNReal.tsum_le_tsum fun h => hPrice (.inl h)).trans hS
  have hB₂ : (∑' k, B₂ k) ≤ b := (ENNReal.tsum_le_tsum fun k => hPrice (.inr (.inl k))).trans hZ
  let pack (n : ℕ) : H × K × (Fin n → I) ≃ (∀ l, I' n l) :=
    ((Equiv.refl H).prodCongr (Fin.consEquiv (fun l => I' n l.succ))).trans (Fin.consEquiv (I' n))
  have hBudget (mass : ∀ n, (∀ l, I' n l) → ℝ≥0∞)
      (hm : ∀ n (p : ∀ l, I' n l), mass n p ≤
        (n+1 : ℝ≥0∞) * ENNReal.ofReal θ^(n+1) *
          (B₁ (p 0) * B₂ (p 1) * ∏ l : Fin n, e (p l.succ.succ))) :
      (∑' n, ∑' p, mass n p) ≤ B := by
    have h := wardTwoRoot_seriesMass_le_of_tupleRows e B₁ B₂ (ENNReal.ofReal θ) hE
      (fun n h k p => mass n (pack n (h,k,p)))
      (fun n h k p => by
        have hBound := hm n (pack n (h,k,p))
        change mass n (pack n (h,k,p)) ≤ (n+1 : ℝ≥0∞) * ENNReal.ofReal θ^(n+1) *
          (B₁ h * B₂ k * ∏ l : Fin n, e (p l)) at hBound
        simpa only [mul_assoc] using hBound)
    refine le_trans ?_ (h.trans (mul_le_mul' (mul_le_mul' le_rfl hB₁) hB₂))
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← (pack n).tsum_eq (mass n), ENNReal.tsum_prod']
    exact le_of_eq (tsum_congr fun _ => ENNReal.tsum_prod')
  have hB : B < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) ha) hb
  have hAssembled : RootedWardRepresented D L hT κ ρ (j+1) (advance D g L j (Q x) (Q y) 0) B ∧
      ‖scalarPart (read D g L false j (Q x) (Q y) 0)‖ₑ ≤ B := by
    refine rootedWardMixed_of_positionRows D g L j hL hT κ ρ hκ hρ
      (Q x) (Q y) hxEven hyEven B B hB hW (I := I') (fun n l k => F (v n l k))
      (fun n l k => m (v n l k)) (fun n l k => hF (v n l k)) (fun n l k => χ (v n l k))
      (fun n l k => ds (v n l k)) (fun n l k => hDs (v n l k)) (fun n l k => μ (v n l k))
      keep hO hLog
      (fun n l u => ?_) (fun n l u => ?_) (fun n p l => ?_) ?_ ?_
    · revert l
      refine Fin.cases ?_ (Fin.cases ?_ (fun l => ?_))
      · simp only [Fin.val_zero, show (0 : ℕ) < 2 by norm_num, ite_true]
        change Summable (fun k : H => ‖(basis _).coord u (Q (rescaleEven ζ
          (rootedJetWord D L (S k).colors (S k).directions (S k).coefficient)))‖)
        refine ((wardRootedProjected_summable D L j κ ρ R hκ hρ hR u S
          (hS.trans_lt ha)).norm.mul_left ‖ζ^(u.card/2)‖).congr fun k => ?_
        exact ((congrArg norm (hScale u (rootedJetWord D L (S k).colors (S k).directions
          (S k).coefficient))).trans (norm_mul _ _)).symm
      · simp only [Fin.val_succ, Fin.val_zero, show (0 : ℕ)+1 < 2 by norm_num, ite_true]
        change Summable (fun k : K => ‖(basis _).coord u (Q (rescaleEven ζ
          (rootedJetWord D L (Z k).colors (Z k).directions (Z k).coefficient)))‖)
        refine ((wardRootedProjected_summable D L j κ ρ R hκ hρ hR u Z
          (hZ.trans_lt hb)).norm.mul_left ‖ζ^(u.card/2)‖).congr fun k => ?_
        exact ((congrArg norm (hScale u (rootedJetWord D L (Z k).colors (Z k).directions
          (Z k).coefficient))).trans (norm_mul _ _)).symm
      · have hl : ¬ l.succ.succ.val < 2 := by simp only [Fin.val_succ]; omega
        change Summable (fun k : I => ‖(basis _).coord u (Q (rescaleEven
          (if l.succ.succ.val < 2 then ζ else 1)
          (rootedJetWord D L (β k) (dirs k)
            (if l.succ.succ.val < 2 then U k else referenceUV_restoreCoefficient T (U k)))))‖)
        simpa only [hl, ite_false, ward_rescaleEven_one, LinearMap.id_apply] using hYs u
    · revert l
      refine Fin.cases ?_ (Fin.cases ?_ (fun l => ?_))
      · simp only [Fin.val_zero, show (0 : ℕ) < 2 by norm_num, ite_true]
        change HasSum (fun k : H => (basis _).coord u (Q (rescaleEven ζ
          (rootedJetWord D L (S k).colors (S k).directions (S k).coefficient))))
          ((basis _).coord u (Q (rescaleEven ζ (Q x))))
        rw [hScale u (Q x), hq x]
        exact ((hX u).mul_left (ζ^(u.card/2))).congr_fun fun k =>
          hScale u (rootedJetWord D L (S k).colors (S k).directions (S k).coefficient)
      · simp only [Fin.val_succ, Fin.val_zero, show (0 : ℕ)+1 < 2 by norm_num, ite_true]
        change HasSum (fun k : K => (basis _).coord u (Q (rescaleEven ζ
          (rootedJetWord D L (Z k).colors (Z k).directions (Z k).coefficient))))
          ((basis _).coord u (Q (rescaleEven ζ (Q y))))
        rw [hScale u (Q y), hq y]
        exact ((hY' u).mul_left (ζ^(u.card/2))).congr_fun fun k =>
          hScale u (rootedJetWord D L (Z k).colors (Z k).directions (Z k).coefficient)
      · have hl : ¬ l.succ.succ.val < 2 := by simp only [Fin.val_succ]; omega
        change HasSum (fun k : I => (basis _).coord u (Q (rescaleEven
          (if l.succ.succ.val < 2 then ζ else 1)
          (rootedJetWord D L (β k) (dirs k)
            (if l.succ.succ.val < 2 then U k else referenceUV_restoreCoefficient T (U k))))))
          ((basis _).coord u (Q O))
        simpa only [hl, ite_false, ward_rescaleEven_one, LinearMap.id_apply] using hY u
    · exact (hPos i (g : ℂ) j hz' L hrL κ hκ (hcap.trans (min_le_left _ _))
        (fun l => χ (v n l (p l))) (fun l => ds (v n l (p l))) (fun l => hDs (v n l (p l)))
        (keep n p) (fun l => if l.val < 2 then ζ else 1) ρ A hρ.le hReserveP (fun l => μ (v n l (p l)))).1 l
    · apply hBudget
      intro n p
      have h := (hPos i (g : ℂ) j hz' L hrL κ hκ (hcap.trans (min_le_left _ _))
        (fun l => χ (v n l (p l))) (fun l => ds (v n l (p l))) (fun l => hDs (v n l (p l)))
        (keep n p) (fun l => if l.val < 2 then ζ else 1) ρ A hρ.le hReserveP (fun l => μ (v n l (p l)))).2
      have hR' : ((2 : ℝ)^(j+1))⁻¹ = R/2 := by dsimp only [R]; rw [pow_succ, mul_inv]; ring
      simp only [hR']
      refine h.trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)) ?_)
      apply mul_le_mul' le_rfl
      exact Finset.prod_le_prod (fun l _ => by
        have h : ¬ l.succ.succ.val < 2 := by simp only [Fin.val_succ]; omega
        simp only [h, ite_false, one_pow, enorm_one, one_mul] <;> exact le_rfl)
    · apply hBudget
      intro n p
      have h := hScalar i (g : ℂ) j hz' L hrL κ hκ (hcap.trans (min_le_right _ _)) (keep n p)
        (fun l => hF (v n l (p l))) (fun l => χ (v n l (p l))) (fun l => ds (v n l (p l)))
        (fun l => hDs (v n l (p l))) (fun l => μ (v n l (p l))) (fun l => if l.val < 2 then ζ else 1) A hReserveS
      refine h.trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)) ?_)
      apply mul_le_mul' le_rfl
      exact Finset.prod_le_prod (fun l _ => by
        have h : ¬ l.succ.succ.val < 2 := by simp only [Fin.val_succ]; omega
        simp only [h, ite_false, one_pow, enorm_one, one_mul] <;> exact le_rfl)
  obtain ⟨hRep, hRead⟩ := hAssembled
  have hX' := (advance_eq_of_receivingMask D g L j x y 0 (Q x) (Q y) 0
    (hq x).symm (hq y).symm rfl)
  refine ⟨rootedWardRepresented_congr_mask D L hT κ ρ (j+1) _ _ B hRep ?_ hX'.2.symm, ?_⟩
  · simp only [advance, map_sub, scalarPart_algebraMap, sub_self]
  · rw [hX'.1]
    exact hRead

end TiltedIsing.Impl.RG.Weak51.WardMerger
