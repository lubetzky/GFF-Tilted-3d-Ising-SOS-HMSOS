-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeGraphRestart
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestart
import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeExponent
import Mathlib.Tactic

/-! # Recursive graph shapes of the actual mode history

At every scale and endpoint order, the incoming normalized potential
has a volume-independent finite set of graph shapes. The signed log
on these words includes the vacuum. The following carry drops scalar
words and inserts the prescribed local coefficients as new leaves.
This is the algebraic part of the GMT20 Appendix B limit (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The complete signed mode input to a shell, as recursive graph shapes. -/
@[expose] noncomputable def taylorModeInputExpansion (P : GMT20Parameters) (c0 t : ℝ)
    (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) :
    ℕ → ℕ → OrderedModeExpansion (irDim c0)
  | 0, n => if n = 0 then quarticModeExpansion c0 (fun _ => t) else .zero _
  | k+1, n =>
    let cov L := P.shellCovariance c0 L k (z L k)
    let G := OrderedModeExpansion.shell (P.taylorModeInputExpansion c0 t z r k) cov (n+1)
    let a L := (1+z L (k+1))⁻¹
    OrderedModeExpansion.sum ![
      G.reweight (fun L d => if d = 0 then 0 else (a L)^(d/2)),
      quadraticModeExpansion c0 (fun L => -a L) (fun L => r L k n),
      quarticModeExpansion c0 (fun L => -(a L)^2 * (r L k n).quartic),
      if n = 0 then quarticModeExpansion c0 (fun _ => t) else .zero _]

private noncomputable def localModeVector (c0 L : ℝ) (b : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    Gen (irDim c0 L) :=
  if h : n ∈ irModes c0 L then Pi.single (phiIdx (irEquiv c0 L (⟨n,h⟩,w)) b) 1 else 0

private theorem iota_localModeVector (c0 L : ℝ) (b : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
    ExteriorAlgebra.ι ℂ (localModeVector c0 L b n w) = phiMode c0 L b n w := by
  unfold localModeVector phiMode
  split_ifs <;> simp only [phi, gen, map_zero]

private theorem quadraticModeSum_mem_degree_two {m : ℕ}
    (v : Bool → ℤ × ℤ → ℤˣ → Gen m) (S : Finset (ℤ × ℤ))
    (f : (ℤ × ℤ) → ℤˣ → ℂ) (c : ℂ) :
    c • (∑ n ∈ S, ∑ w, f n w • (ExteriorAlgebra.ι ℂ (v true n w) *
      ExteriorAlgebra.ι ℂ (v false n w))) ∈ ⋀[ℂ]^2 (Gen m) := by
  let K : Submodule ℂ (Alg m) := ⋀[ℂ]^2 (Gen m)
  change _ ∈ K
  refine K.smul_mem _ (K.sum_mem fun n _ => K.sum_mem fun w _ => K.smul_mem _ ?_)
  let p : Fin 2 → Gen m := ![v true n w, v false n w]
  have hword : ExteriorAlgebra.ιMulti ℂ 2 p ∈ K :=
    ExteriorAlgebra.ιMulti_range ℂ 2 ⟨p, rfl⟩
  simpa only [p, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one] using hword

private theorem quarticModeSum_mem_degree_four {m : ℕ}
    (v : Bool → ℤ × ℤ → ℤˣ → Gen m) (S : Finset (ℤ × ℤ)) (c : ℂ) :
    c • (∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ S,
      ExteriorAlgebra.ι ℂ (v true a 1) * ExteriorAlgebra.ι ℂ (v false b 1) *
      ExteriorAlgebra.ι ℂ (v true d (-1)) *
      ExteriorAlgebra.ι ℂ (v false (a-b+d) (-1))) ∈ ⋀[ℂ]^4 (Gen m) := by
  let K : Submodule ℂ (Alg m) := ⋀[ℂ]^4 (Gen m)
  change _ ∈ K
  refine K.smul_mem _ (K.sum_mem fun a _ => K.sum_mem fun b _ => K.sum_mem fun d _ => ?_)
  let w : Fin 4 → Gen m :=
    ![v true a 1, v false b 1, v true d (-1), v false (a-b+d) (-1)]
  have hword : ExteriorAlgebra.ιMulti ℂ 4 w ∈ ⋀[ℂ]^4 (Gen m) :=
    ExteriorAlgebra.ιMulti_range ℂ 4 ⟨w, rfl⟩
  simpa only [w, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, mul_assoc]
    using hword

private theorem localQuadratic_mem_degree_two (c0 L : ℝ) (r : LocalValues) :
    localQuadratic c0 L r.nu r.grad ∈ ⋀[ℂ]^2 (Gen (irDim c0 L)) := by
  let f (n : ℤ × ℤ) (w : ℤˣ) := r.nu w + ((adaptedMode L n).1 : ℂ)*(r.grad w).1 +
    ((adaptedMode L n).2 : ℂ)*(r.grad w).2
  simpa only [localQuadratic, iota_localModeVector, f] using
    quadraticModeSum_mem_degree_two (localModeVector c0 L) (irModes c0 L) f (((L : ℂ)^2)⁻¹)

private theorem localQuartic_mem_degree_four (c0 L : ℝ) :
    localQuartic c0 L ∈ ⋀[ℂ]^4 (Gen (irDim c0 L)) := by
  simpa only [localQuartic, iota_localModeVector] using
    quarticModeSum_mem_degree_four (localModeVector c0 L) (irModes c0 L) (((L : ℂ)^6)⁻¹)

private theorem map_rescaleEven_localValuesPolynomial_graph (c0 L : ℝ) (c : ℂ) (r : LocalValues) :
    ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (rescaleEven c (localValuesPolynomial c0 L r)) =
      c • ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (localQuadratic c0 L r.nu r.grad) +
      (c^2*r.quartic) • ExteriorAlgebra.map (splitModeGen (irDim c0 L)) (localQuartic c0 L) := by
  rw [localValuesPolynomial, map_add, map_smul,
    rescaleEven_of_mem_exteriorPower c _ (localQuadratic_mem_degree_two c0 L r),
    rescaleEven_of_mem_exteriorPower c _ (localQuartic_mem_degree_four c0 L)]
  simp only [map_add, map_smul, smul_smul, show (2 : ℕ)/2 = 1 by rfl,
    show (4 : ℕ)/2 = 2 by rfl, pow_one]
  rw [mul_comm r.quartic]

private theorem modeExpansion_eval_sigma {D : ℝ → ℕ}
    (G : OrderedModeExpansion D) (L : ℝ) :
    G.eval L = ∑ s : Σ b : G.Shape, G.Assignment L b,
      G.weight L s.1 s.2 • ExteriorAlgebra.ιMulti ℂ (G.valence s.1)
        (fun j => Pi.single (G.label L s.1 s.2 j) 1) := by
  symm
  exact Fintype.sum_sigma (fun s : Σ b : G.Shape, G.Assignment L b =>
    G.weight L s.1 s.2 • ExteriorAlgebra.ιMulti ℂ (G.valence s.1)
      (fun j => Pi.single (G.label L s.1 s.2 j) 1))

private theorem modeExpansion_eval_nonemptyReweight {D : ℝ → ℕ}
    (G : OrderedModeExpansion D) (L : ℝ) (a : ℝ → ℂ) :
    (G.reweight (fun L' d => if d = 0 then 0 else (a L')^(d/2))).eval L =
      ∑ s : Σ b : G.Shape, G.Assignment L b,
        if G.valence s.1 = 0 then 0 else ((a L)^(G.valence s.1/2)*G.weight L s.1 s.2) •
          ExteriorAlgebra.ιMulti ℂ (G.valence s.1) (fun j => Pi.single (G.label L s.1 s.2 j) 1) := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro m _
  change ((if G.valence b = 0 then 0 else (a L)^(G.valence b/2)) * G.weight L b m) • _ = _
  by_cases hd : G.valence b = 0
  · simp only [ite_eq_left hd, zero_mul, zero_smul]
  · rw [ite_eq_right hd, ite_eq_right hd]
    rfl

private theorem eval_modeInputRestart_of_shellEval (P : GMT20Parameters) (c0 t L : ℝ)
    (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ)
    (G : OrderedModeExpansion (irDim c0))
    (hG : G.eval L = siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z L k)))
      (fun q => ExteriorAlgebra.map (splitModeGen (irDim c0 L))
        (rescaleEven (1+z L k)⁻¹ (P.taylorUnprojectedModeHistory c0 t L (z L) (r L) k q) +
          if q = 0 then (t : ℂ) • localQuartic c0 L else 0)) (n+1)) :
    let a L := (1+z L (k+1))⁻¹
    (OrderedModeExpansion.sum ![
      G.reweight (fun L d => if d = 0 then 0 else (a L)^(d/2)),
      quadraticModeExpansion c0 (fun L => -a L) (fun L => r L k n),
      quarticModeExpansion c0 (fun L => -(a L)^2 * (r L k n).quartic),
      if n = 0 then quarticModeExpansion c0 (fun _ => (t : ℂ)) else .zero _]).eval L =
      ExteriorAlgebra.map (splitModeGen (irDim c0 L))
        (rescaleEven (a L) (P.taylorUnprojectedModeHistory c0 t L (z L) (r L) (k+1) n) +
          if n = 0 then (t : ℂ) • localQuartic c0 L else 0) := by
  intro a
  let hw := hG.symm.trans (modeExpansion_eval_sigma G L)
  have carry := P.taylorUnprojectedModeHistory_succ_eq_orderedCarry_of_shellWords c0 t L
    (z L) (r L) k n (fun s : Σ b : G.Shape, G.Assignment L b => G.valence s.1)
    (fun s => G.weight L s.1 s.2) (fun s j => Pi.single (G.label L s.1 s.2 j) 1) hw (a L)
  have hbare :
      (if n = 0 then quarticModeExpansion c0 (fun _ => (t : ℂ)) else .zero _ :
        OrderedModeExpansion (irDim c0)).eval L =
        ExteriorAlgebra.map (splitModeGen (irDim c0 L))
          (if n = 0 then (t : ℂ) • localQuartic c0 L else 0) := by
    split_ifs <;> simp only [eval_quarticModeExpansion, OrderedModeExpansion.eval_zero,
      map_smul, map_zero]
  rw [OrderedModeExpansion.eval_sum, Fin.sum_univ_four]
  change (G.reweight (fun L d => if d = 0 then 0 else (a L)^(d/2))).eval L +
    (quadraticModeExpansion c0 (fun L => -a L) (fun L => r L k n)).eval L +
    (quarticModeExpansion c0 (fun L => -(a L)^2 * (r L k n).quartic)).eval L +
    (if n = 0 then quarticModeExpansion c0 (fun _ => (t : ℂ)) else .zero _ :
      OrderedModeExpansion (irDim c0)).eval L = _
  rw [modeExpansion_eval_nonemptyReweight G L a, eval_quadraticModeExpansion, eval_quarticModeExpansion,
    hbare, map_add, carry, map_rescaleEven_localValuesPolynomial_graph]
  rw [sub_add_eq_sub_sub]
  simp only [neg_smul, neg_mul, sub_eq_add_neg]

/-- Evaluation of the recursive shapes is exactly the actual
unprojected normalized mode input at each prescribed endpoint order. -/
theorem eval_taylorModeInputExpansion (P : GMT20Parameters) (c0 t L : ℝ)
    (z : ℝ → ℕ → ℂ) (r : ℝ → ℕ → ℕ → LocalValues) (k n : ℕ) :
    (P.taylorModeInputExpansion c0 t z r k n).eval L =
      ExteriorAlgebra.map (splitModeGen (irDim c0 L))
        (rescaleEven (1+z L k)⁻¹ (P.taylorUnprojectedModeHistory c0 t L (z L) (r L) k n) +
          if n = 0 then (t : ℂ) • localQuartic c0 L else 0) := by
  induction k generalizing n with
  | zero =>
    simp only [taylorModeInputExpansion, taylorUnprojectedModeHistory, map_zero, zero_add]
    split_ifs
    · rw [eval_quarticModeExpansion, map_smul]
    · rw [OrderedModeExpansion.eval_zero, map_zero]
  | succ k ih =>
    let W := P.taylorModeInputExpansion c0 t z r k
    let g L := P.shellCovariance c0 L k (z L k)
    rw [taylorModeInputExpansion]
    refine P.eval_modeInputRestart_of_shellEval c0 t L z r k n (OrderedModeExpansion.shell W g (n+1)) ?_
    rw [OrderedModeExpansion.eval_shell W g (n+1) L]
    unfold W g
    simp_rw [ih]

end TiltedIsing.Impl.Reference.GMT20Parameters
