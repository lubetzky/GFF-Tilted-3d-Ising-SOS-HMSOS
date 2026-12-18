-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumTreeMass
public import TiltedIsing.Impl.Reference.C3WardVacuumParity
public import TiltedIsing.Impl.Reference.C3QuarticSlowProbeMass
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHistoryBound
import TiltedIsing.Impl.Reference.C3WardVacuumDilation
import all TiltedIsing.Impl.Reference.C3WardVacuumAritySum
import Mathlib.Tactic

/-! # Restored histories with a bounded slow Fourier factor -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The rooted shell-history estimate retains a bounded position-dependent
slow coefficient inside the signed integral. Its bound contributes once,
alongside the interpolated residual determinant. -/
theorem packet7C3OccupiedHistory_integral_le_of_slowFactor
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (hc : 0 < c) (hL : 0 < L)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2) (root : Fin (n+1))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (b k).1) (fun k => (w k).1))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (E : (∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (B : ℝ≥0∞) (hE : ∀ x, ‖E x‖ₑ ≤ B) :
    let G := ReferenceUVSquareTorus L
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let ch (a : Bool) : ℤˣ := if a then 1 else -1
    let C (x : X) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      if χ i = ψ k then
        -packet7C3WardVacuumPosition P c L j z (ch (χ i))
          (x (b i).1 (.inl (b i).2) - x (w k).1 (.inl (w k).2))
      else 0
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K i))
    let Γ := 2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j)
    ‖∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det) *
        contractionCovarianceProduct (C x) H.val * E x ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      ((B * ENNReal.ofReal (Γ^(m-S.toList.length))) * ∏ i, (K i).variation Set.univ) *
        ((volume : Measure G) Set.univ * ∏ k : Fin S.toList.length,
          ∫⁻ x, packet7C3WardVacuumEdgeMass P c L j z
            (ch (χ (jetKernelOneStepHistoryBlackEmbedding H.val k))) x ∂volume) := by
  classical
  intro G X ch C σ Γ
  let V := {v : Fin (n+1) // v ≠ root}
  let T := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) S
  let hT : T.Connected := (wickSpanningTrees_isTree hS).connected
  let p := renormalizedAnchorParent T hT root
  let e := jetKernelOneStepParentLineIndex S hS root
  let A (i : V) := jetKernelOneStepHistoryBlackEmbedding H.val (e i)
  let D (i : V) := jetKernelOneStepHistoryWhiteEmbedding H.val (e i)
  let W (x : X) := ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det
  have hr (i : Fin (n+1)) (hi : i ≠ root) : T.dist root root < T.dist i root := by
    rw [SimpleGraph.dist_self]
    exact hT.pos_dist_of_ne hi
  have hW (x : X) : ‖W x‖ₑ ≤ ENNReal.ofReal (Γ^(m-S.toList.length)) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (packet7C3WardVacuumResidualIntegral_le P c L hc hL j z hz χ ψ
      (fun k => x (b k).1 (.inl (b k).2)) (fun k => x (w k).1 (.inl (w k).2))
      S (fun k => (b k).1) (fun k => (w k).1) H.val)
  have hSlot (i : V) : ∃ (a : Fin (f (p i))) (d : Fin (f i.val)), ∀ x : X,
      ‖C x (A i) (D i)‖ₑ ≤
        ‖packet7C3WardVacuumPosition P c L j z (ch (χ (A i)))
          (x i.val (.inl d) - x (p i) (.inl a))‖ₑ := by
    have he : s((b (A i)).1, (w (D i)).1) = s(i.val, p i) :=
      jetKernelOneStep_parent_line_endpoints S hS root _ _ H i
    have hC (x : X) : ‖C x (A i) (D i)‖ₑ ≤
        ‖packet7C3WardVacuumPosition P c L j z (ch (χ (A i)))
          (x (b (A i)).1 (.inl (b (A i)).2) - x (w (D i)).1 (.inl (w (D i)).2))‖ₑ := by
      unfold C
      simp only [Matrix.of_apply]
      split
      · simp only [enorm_neg, le_refl]
      · simp
    rcases Sym2.eq_iff.mp he with ⟨hb,hw⟩ | ⟨hb,hw⟩
    · refine ⟨hw ▸ (w (D i)).2, hb ▸ (b (A i)).2, fun x => (hC x).trans_eq ?_⟩
      generalize b (A i) = b₀ at hb ⊢
      generalize w (D i) = w₀ at hw ⊢
      rcases b₀ with ⟨v,b'⟩
      rcases w₀ with ⟨u,w'⟩
      dsimp only at hb hw
      subst v u
      rfl
    · refine ⟨hb ▸ (b (A i)).2, hw ▸ (w (D i)).2, fun x => (hC x).trans_eq ?_⟩
      generalize b (A i) = b₀ at hb ⊢
      generalize w (D i) = w₀ at hw ⊢
      rcases b₀ with ⟨u,b'⟩
      rcases w₀ with ⟨v,w'⟩
      dsimp only at hb hw
      subst v u
      simp only [← ofReal_norm]
      congr 1
      rw [← neg_sub, packet7C3WardVacuumPosition_norm_neg P c L hc hL j z]
  choose a d hd using hSlot
  have hLines (x : X) : ‖contractionCovarianceProduct (C x) H.val‖ₑ ≤
      ∏ i : V, ‖packet7C3WardVacuumPosition P c L j z (ch (χ (A i)))
        (x i.val (.inl (d i)) - x (p i) (.inl (a i)))‖ₑ := by
    rw [jetKernelOneStep_history_covariance_prod, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    rw [← Equiv.prod_comp e (fun k : Fin S.toList.length =>
      ENNReal.ofReal ‖C x (jetKernelOneStepHistoryBlackEmbedding H.val k)
        (jetKernelOneStepHistoryWhiteEmbedding H.val k)‖)]
    exact Finset.prod_le_prod' fun i _ => by simpa only [A,D,ofReal_norm] using hd i x
  have h := packet7C3WardVacuumTree_integral_le_of_pointwise P c L hL j z root
    (fun i => T.dist i root) hr p (renormalizedAnchorParent_decreases T hT root)
    a d (fun i => ch (χ (A i))) K
    (fun x => W x * contractionCovarianceProduct (C x) H.val * E x)
    (B * ENNReal.ofReal (Γ^(m-S.toList.length))) (fun x => by
      rw [enorm_mul, enorm_mul]
      exact (mul_le_mul' (mul_le_mul' (hW x) (hLines x)) (hE x)).trans_eq (by ac_rfl))
  dsimp only [A] at h
  rw [Equiv.prod_comp e (fun k : Fin S.toList.length =>
    ∫⁻ x, packet7C3WardVacuumEdgeMass P c L j z
      (ch (χ (jetKernelOneStepHistoryBlackEmbedding H.val k))) x ∂volume)] at h
  exact h

/-- The actual slow wedge in a restored row supplies its own inverse
Fourier area and its degree factorial. The area on the right is the
single free translation of the connected tree. -/
theorem packet7C3OccupiedHistoryWedge_integral_le
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (hc : 0 < c) (hL : 0 < L)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2) (root : Fin (n+1))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (b k).1) (fun k => (w k).1))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (c₀ L₀ : ℝ) (a : ℂ) (u : Finset (Fin (2 * irDim c₀ L₀)))
    (s : Fin u.card → Σ i, Fin (f i)) (β : Fin u.card → Bool × Bool) :
    let G := ReferenceUVSquareTorus L
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let ch (a : Bool) : ℤˣ := if a then 1 else -1
    let C (x : X) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
      if χ i = ψ k then
        -packet7C3WardVacuumPosition P c L j z (ch (χ i))
          (x (b i).1 (.inl (b i).2) - x (w k).1 (.inl (w k).2))
      else 0
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K i))
    let Γ := 2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j)
    let E (x : X) := (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card (fun i =>
      phiGen (shiftGen (packet7C3RetainedPositionProbe c₀ L₀ L a (β i) (x (s i).1 (.inl (s i).2))))))
    let B := ENNReal.ofReal ((u.card.factorial : ℝ) * (‖a⁻¹‖ * (L^2)⁻¹)^u.card)
    ‖∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det) *
        contractionCovarianceProduct (C x) H.val * E x ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      ((B * ENNReal.ofReal (Γ^(m-S.toList.length))) * ∏ i, (K i).variation Set.univ) *
        ((volume : Measure G) Set.univ * ∏ k : Fin S.toList.length,
          ∫⁻ x, packet7C3WardVacuumEdgeMass P c L j z
            (ch (χ (jetKernelOneStepHistoryBlackEmbedding H.val k))) x ∂volume) := by
  intro G X ch C σ Γ E B
  apply packet7C3OccupiedHistory_integral_le_of_slowFactor P c L hc hL j z hz root S hS b w χ ψ H K E B
  intro x
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal
    (packet7C3OccupiedSlowWedge_coord_norm_le c₀ L₀ L a u β (fun i => x (s i).1 (.inl (s i).2)))

/-- Changing length units in the fast covariance multiplies the signed
history by one factor per contracted pair. The slow coefficient is
evaluated in its original transported coordinates inside both integrals. -/
theorem packet7C3OccupiedHistoryIntegral_eq_dilated
    {n m : ℕ} {f : Fin n → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    [Fact (0 < s*L)] (j : ℕ) (z : ℂ)
    (S : Finset (ForestPair (Fin n))) (b w : Fin m → Σ i, Fin (f i))
    (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (b k).1) (fun k => (w k).1))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (E : (∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) → ℂ) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let C (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun i k => ∑ l,
        packet7C3RetainedPositionProbe c L T a (χ i,true) (x (b i).1 (.inl (b i).2))
          (TwoBlock.phiIdx l false) *
        packet7C3WardShellVacuumCovariance P c L j z l *
        packet7C3RetainedPositionProbe c L T a (ψ k,false) (x (w k).1 (.inl (w k).2))
          (TwoBlock.phiIdx l true)
    let D (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun i k => if χ i = ψ k then
        -packet7C3WardVacuumPosition P 2 T j z (if χ i then 1 else -1)
          (x (b i).1 (.inl (b i).2) - x (w k).1 (.inl (w k).2))
        else 0
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (K i))
    (∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det) *
      contractionCovarianceProduct (C x) H.val * E x
      ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) =
      (-(P.sqrtDisc : ℂ))^m *
        (∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (D x) t H.val).det) *
          contractionCovarianceProduct (D x) H.val * E x
          ∂[ContinuousLinearMap.mul ℝ ℂ; σ]) := by
  intro c T a C D σ
  let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let α : ℂ := -(P.sqrtDisc : ℂ)
  have hMatrix (x : X) : C x = α • D x := by
    ext i k
    have he := packet7C3WardRetainedVacuumProbe_contract P s L hs hL j z (χ i) (ψ k)
      (x (b i).1 (.inl (b i).2)) (x (w k).1 (.inl (w k).2))
    dsimp only at he
    simp only [C, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [he]
    by_cases h : χ i = ψ k
    · simp only [if_pos h, D, Matrix.of_apply]
      rw [← neg_sub (x (b i).1 (.inl (b i).2)),
        packet7C3WardVacuumPosition_neg P 2 T (by norm_num) (mul_pos hs hL)]
    · simp only [D, Matrix.of_apply, if_neg h, mul_zero]
  have hα : α^m = ((-P.sqrtDisc)^m : ℝ) := by simp only [α, Complex.ofReal_pow, Complex.ofReal_neg]
  simp_rw [hMatrix, wardVacuumHistoryWeight_smul, mul_assoc, hα, ← Complex.real_smul]
  rw [VectorMeasure.integral_fun_smul]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg]

/-- A row of the actual retained-probe contraction is bounded in
radius-two units with the determinant conversion per fast pair and
the inverse area per surviving Fourier field. -/
theorem packet7C3OccupiedRetainedHistory_integral_le
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)]
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2) (root : Fin (n+1))
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (b k).1) (fun k => (w k).1))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (u : Finset (Fin (2 * irDim (2*s) L)))
    (v : Fin u.card → Σ i, Fin (f i)) (β : Fin u.card → Bool × Bool) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let G := ReferenceUVSquareTorus T
    let X := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let C (x : X) : Matrix (Fin m) (Fin m) ℂ :=
      Matrix.of fun i k => ∑ l,
        packet7C3RetainedPositionProbe c L T a (χ i,true) (x (b i).1 (.inl (b i).2))
          (phiIdx l false) * packet7C3WardShellVacuumCovariance P c L j z l *
        packet7C3RetainedPositionProbe c L T a (ψ k,false) (x (w k).1 (.inl (w k).2))
          (phiIdx l true)
    let σ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (K i))
    let Γ := 2 * (192*2/(Real.pi^2*P.sqrtDisc)/2^j)
    let E (x : X) := (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card (fun i =>
      phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (β i) (x (v i).1 (.inl (v i).2))))))
    let B := ENNReal.ofReal ((u.card.factorial : ℝ) * (‖a⁻¹‖ * (T^2)⁻¹)^u.card)
    ‖∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det) *
        contractionCovarianceProduct (C x) H.val * E x ∂[ContinuousLinearMap.mul ℝ ℂ; σ]‖ₑ ≤
      ENNReal.ofReal (P.sqrtDisc^m) *
        (((B * ENNReal.ofReal (Γ^(m-S.toList.length))) * ∏ i, (K i).variation Set.univ) *
          ((volume : Measure G) Set.univ * ∏ k : Fin S.toList.length,
            ∫⁻ x, packet7C3WardVacuumEdgeMass P 2 T j z
              (if χ (jetKernelOneStepHistoryBlackEmbedding H.val k) then 1 else -1) x ∂volume)) := by
  intro c T a G X C σ Γ E B
  have h := packet7C3OccupiedHistoryIntegral_eq_dilated P s L hs hL j z S b w χ ψ H K E
  dsimp only at h
  rw [h, enorm_mul, ← ofReal_norm ((-(P.sqrtDisc : ℂ))^m), norm_pow, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.sqrtDisc_pos]
  exact mul_le_mul' le_rfl
    (packet7C3OccupiedHistoryWedge_integral_le P 2 T (by norm_num) (mul_pos hs hL) j z hz
      root S hS b w χ ψ H K c L a u v β)

end TiltedIsing.Impl.Reference
