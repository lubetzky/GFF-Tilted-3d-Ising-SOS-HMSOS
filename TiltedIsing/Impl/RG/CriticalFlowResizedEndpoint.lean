-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowFixedDispersionStatement
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import TiltedIsing.Impl.RG.JetKernelEndpointWeight
import TiltedIsing.Impl.RG.JetKernelInitialTrimBound
import Mathlib.Tactic

/-! # Endpoint norm at the starting cutoff of the sampled flow -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators ENNReal

private theorem packetFour_edgeLength_le_treeLength {n : ℕ} (hn : 0 < n)
    (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℤ × ℤ) (i j : Fin n) :
    conditionalRGScaledEdgeLength s (x i) (x j) ≤ conditionalRGPositionTreeLength s x := by
  classical
  let nonemptyPositions : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, _, hT⟩ := (SimpleGraph.connected_top (V := Fin n)).exists_isTree_le
  apply le_csInf (show {r : ℝ | ∃ G : SimpleGraph (Fin n),
    G.IsTree ∧ r = conditionalRGPositionTreeCost s x G}.Nonempty from ⟨_, T, hT, rfl⟩)
  rintro _ ⟨G, hG, rfl⟩
  let d (u v : Fin n) := conditionalRGScaledEdgeLength s (x u) (x v)
  let cost : Sym2 (Fin n) → ℝ := Sym2.lift ⟨d, jetSourceEdgeLength_symm s x⟩
  have hCost (u v : Fin n) : cost s(u,v) = d u v := rfl
  have hNonneg (z : Sym2 (Fin n)) : 0 ≤ cost z := by
    induction z using Sym2.ind with
    | h u v => rw [hCost]; exact Real.sqrt_nonneg _
  have hWalk {u v : Fin n} (p : G.Walk u v) (hp : p.IsPath) :
      d u v ≤ ∑ z ∈ p.edges.toFinset, cost z := by
    induction p with
    | nil => simp [d, conditionalRGScaledEdgeLength, momentumNorm]
    | @cons u v w huv p ih =>
      obtain ⟨hPath, _⟩ := (SimpleGraph.Walk.cons_isPath_iff huv p).mp hp
      have hFresh : s(u,v) ∉ p.edges :=
        (List.nodup_cons.mp (by
          simpa only [SimpleGraph.Walk.edges_cons] using hp.isTrail.edges_nodup)).1
      rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa only [List.mem_toFinset] using hFresh), hCost]
      exact (jetSourceEdgeLength_triangle s hs _ _ _).trans (add_le_add le_rfl (ih hPath))
  let edges := (Finset.univ : Finset (Fin n × Fin n)).filter (fun uv => uv.1 < uv.2 ∧ G.Adj uv.1 uv.2)
  let forget (uv : Fin n × Fin n) : Sym2 (Fin n) := s(uv.1,uv.2)
  have hInj : Set.InjOn forget ↑edges := by
    intro a ha b hb h
    rcases Sym2.mk_eq_mk_iff.mp h with hSame | hSwap
    · exact hSame
    · have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      rw [hSwap] at ha'
      exact (lt_asymm hb' ha').elim
  obtain ⟨p, hp⟩ := hG.connected.exists_isPath i j
  have hSubset : p.edges.toFinset ⊆ edges.image forget := by
    intro z hz
    induction z using Sym2.ind with
    | h u v =>
      have hAdj : G.Adj u v := p.adj_of_mem_edges (List.mem_toFinset.mp hz)
      rcases lt_or_gt_of_ne hAdj.ne with hlt | hgt
      · exact Finset.mem_image.mpr ⟨(u,v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt,hAdj⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(v,u), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgt,hAdj.symm⟩,
          Sym2.eq_swap⟩
  change d i j ≤ _
  calc
    _ ≤ ∑ z ∈ p.edges.toFinset, cost z := hWalk p hp
    _ ≤ ∑ z ∈ edges.image forget, cost z :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ => hNonneg z)
    _ = conditionalRGPositionTreeCost s x G := by
      rw [Finset.sum_image hInj]
      simp only [edges, forget, hCost, Finset.sum_filter]
      exact Finset.sum_product _ _ _

private theorem packetFour_outerMomentWeight_le_halfCutoff {n : ℕ} (hn : 0 < n)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (x : Fin n → ℤ × ℤ) :
    jetInitialMomentWeight κ (2 * s) x ≤
      4 * ((1 + s * conditionalRGTupleDiameter x) ^ 2 *
        Real.exp (2 * κ * conditionalRGPositionTreeLength s x)) := by
  have hd := jetPositionDiameter_le_sourceDiameter hn x
  have hWeight : jetPositionWeight κ (2 * s) x ≤
      Real.exp (2 * κ * conditionalRGPositionTreeLength s x) := by
    have hR : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have he : Real.sqrt ((2 * s) * (jetPositionDiameter x : ℝ)) ≤
        2 * conditionalRGPositionTreeLength s x := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      have hTree (i j : Fin n) := packetFour_edgeLength_le_treeLength hn s hs x i j
      let u : Fin n := ⟨0, hn⟩
      obtain ⟨ij, _, hMax⟩ := Finset.exists_mem_eq_sup Finset.univ
        (show (Finset.univ : Finset (Fin n × Fin n)).Nonempty from ⟨(u,u), Finset.mem_univ _⟩)
        (fun ij : Fin n × Fin n => ‖rgIntegerDisplacement (x ij.1 - x ij.2)‖₊)
      have hEdge : Real.sqrt (s * (jetPositionDiameter x : ℝ)) ≤
          conditionalRGScaledEdgeLength s (x ij.1) (x ij.2) := by
        change Real.sqrt (s * (Finset.univ.sup _ : NNReal)) ≤ _
        rw [hMax]
        apply Real.sqrt_le_sqrt
        apply mul_le_mul_of_nonneg_left _ hs
        simpa [rgIntegerDisplacement, Int.cast_sub] using
          momentumProductNorm_le (rgIntegerDisplacement (x ij.1 - x ij.2))
      exact mul_le_mul hR (hEdge.trans (hTree ij.1 ij.2)) (Real.sqrt_nonneg _)
        (zero_le_two)
    unfold jetPositionWeight
    apply Real.exp_le_exp.mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left he hκ
  have hMom : (1 + (2 * s) * (jetPositionDiameter x : ℝ)) ^ 2 ≤
      4 * (1 + s * conditionalRGTupleDiameter x) ^ 2 := by
    calc
      _ ≤ (2 * (1 + s * conditionalRGTupleDiameter x)) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity) _ 2
        linarith only [mul_le_mul_of_nonneg_left hd hs]
      _ = _ := by ring
  unfold jetInitialMomentWeight
  rw [← mul_assoc]
  exact mul_le_mul hMom hWeight (Real.exp_pos _).le
    (mul_nonneg (by norm_num) (sq_nonneg _))

private theorem packetFour_initialMoment_le_halfCutoffEndpoint
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hdegree : Real.sqrt 2 * ρ ≤ ε.val⁻¹) :
    W.toJetKernel.initialMomentNorm κ.val ρ (2 * s.val) ≤
      conditionalRGInfraredEndpointNorm ε s κ W.kernel := by
  let R := Real.sqrt 2
  have hR : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  have hR₂ : R ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold JetKernel.initialMomentNorm conditionalRGInfraredEndpointNorm
  simp only [Real.rpow_eq_pow]
  refine ENNReal.summable.tsum_le_tsum_of_inj (fun n : ℕ => n + 2)
    (by intro a b h; dsimp at h; omega) (fun _ _ => bot_le) ?_ ENNReal.summable
  intro n
  by_cases heven : Even (n + 2)
  · rw [dite_eq_left ⟨by omega, heven⟩]
    let m := n + 2
    let x : ℝ := (m : ℝ) / 2 - 2
    let M := ⨆ root : ℤ × ℤ, ∑' α : Fin m → Fin 4, ∑' y : Fin m → ℤ × ℤ,
      if y 0 = root then ENNReal.ofReal (‖W.kernel m α y‖ *
        (1 + s.val * conditionalRGTupleDiameter y) ^ 2 *
        Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val y)) else 0
    have hMass : W.toJetKernel.initialMomentMass κ.val (2 * s.val) n ≤ 4 * M := by
      let M₀ := ∑' α : Fin m → Fin 4, ∑' y : Fin m → ℤ × ℤ,
        if y 0 = 0 then ENNReal.ofReal (‖W.kernel m α y‖ *
          (1 + s.val * conditionalRGTupleDiameter y) ^ 2 *
          Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val y)) else 0
      have hM₀ : M₀ ≤ M := by
        dsimp only [M₀, M]
        exact le_iSup (fun root : ℤ × ℤ =>
          ∑' α : Fin m → Fin 4, ∑' y : Fin m → ℤ × ℤ,
            if y 0 = root then ENNReal.ofReal (‖W.kernel m α y‖ *
              (1 + s.val * conditionalRGTupleDiameter y) ^ 2 *
              Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val y)) else 0) 0
      refine (show W.toJetKernel.initialMomentMass κ.val (2 * s.val) n ≤ 4 * M₀ from ?_).trans
        (mul_le_mul_right hM₀ 4)
      unfold M₀
      rw [W.toJetKernel_initialMomentMass, tsum_fintype, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro α _
      have hSub := tsum_subtype {y : Fin m → ℤ × ℤ | y 0 = 0}
        (fun y => ENNReal.ofReal (‖W.kernel m α y‖ *
          (1 + s.val * conditionalRGTupleDiameter y) ^ 2 *
          Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val y)))
      simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hSub
      rw [← hSub, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro y
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      apply ENNReal.ofReal_le_ofReal
      have hWeight := packetFour_outerMomentWeight_le_halfCutoff (n := n + 2) (by omega)
        κ.val s.val κ.property.le s.property.le y.val
      exact (mul_le_mul_of_nonneg_left hWeight (norm_nonneg (W.kernel m α y.val))).trans_eq (by ring)
    have hDegree : 4 * (ρ ^ m * (2 * s.val) ^ x) ≤ ε.val ^ (-(m : ℝ)) * s.val ^ x := by
      have hPow : 4 * (R ^ 2) ^ x = R ^ m := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R m]
        have h4 : (4 : ℝ) = R ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hR₂]
          norm_num
        rw [h4, ← Real.rpow_add hR]
        congr 1
        dsimp [x]
        ring
      rw [← hR₂, Real.mul_rpow (sq_nonneg R) s.property.le]
      have hEq : 4 * (ρ ^ m * ((R ^ 2) ^ x * s.val ^ x)) =
          (ρ ^ m * (4 * (R ^ 2) ^ x)) * s.val ^ x := by ring
      rw [hEq, hPow, mul_comm (ρ ^ m), ← mul_pow, Real.rpow_neg ε.property.1.le,
        Real.rpow_natCast]
      have h := pow_le_pow_left₀ (mul_nonneg hR.le hρ) hdegree m
      rw [inv_pow] at h
      exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg s.property.le _)
    have hFact : (Nat.factorial (n + 1) : ENNReal)⁻¹ =
        ENNReal.ofReal ((Nat.factorial (n + 1) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
    rw [show (n : ℝ) + 2 = (m : ℝ) by simp [m]]
    change ENNReal.ofReal (ρ ^ m * (2 * s.val) ^ x) *
      ((Nat.factorial (n + 1) : ENNReal)⁻¹ * W.toJetKernel.initialMomentMass κ.val (2 * s.val) n) ≤
      ENNReal.ofReal (ε.val ^ (-(m : ℝ)) * s.val ^ x / (Nat.factorial (m - 1) : ℝ)) * M
    calc
      _ ≤ ENNReal.ofReal (ρ ^ m * (2 * s.val) ^ x) *
          ((Nat.factorial (n + 1) : ENNReal)⁻¹ * (4 * M)) :=
        mul_le_mul_right (mul_le_mul_right hMass _) _
      _ = (ENNReal.ofReal (4 * (ρ ^ m * (2 * s.val) ^ x)) *
          (Nat.factorial (n + 1) : ENNReal)⁻¹) * M := by
        rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_ofNat]
        ring
      _ ≤ _ := by
        have hNonneg : 0 ≤ ε.val ^ (-(m : ℝ)) * s.val ^ x :=
          mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.rpow_nonneg s.property.le _)
        rw [hFact, div_eq_mul_inv, ENNReal.ofReal_mul hNonneg]
        exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hDegree) _) _
  · rw [dite_eq_right (fun h => heven h.2)]
    have hz (a : Fin (n + 2) → JetLeg) (z : RGAnchoredPositionTuple (n + 1)) :
        W.toJetKernel.value (n + 2) a z.val = 0 :=
      W.toJetKernel.support _ _ (fun h => heven h.2.1) _
    simp [JetKernel.initialMomentMass, hz]

/-- The fixed-dispersion endpoint pays the outer trim at the same
spatial exponent. The factor 2 in the source tree weight absorbs the
factor √2 from the half-to-outer change of scale. The degree reserve
absorbs the growth of the engineering and moment weights. -/
theorem packetFour_initialTrim_le_of_halfCutoffEndpoint :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (D : AdaptedInfraredCutoffData) (κ : {u : ℝ // 0 < u}), κ.val ≤ a →
        ∀ (ρ : ℝ), 0 ≤ ρ →
        ∀ (ε : ConditionalRGDegreeParameter), Real.sqrt 2 * ρ * ε.val ≤ 1 →
        ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p) (δ : ℝ),
          conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ W.kernel ≤
            ENNReal.ofReal δ →
          let V : JetKernel D.shell.p := hp ▸ W.toJetKernel
          (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
            κ.val ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨cS, a, hcS, ha, hTrim⟩ :=
    @JetKernel.trim_initialMomentNorm_le coefficientRgReferenceSampler
  have hC : 0 < 3 * cS := mul_pos (by norm_num) (zero_lt_one.trans_le hcS)
  refine ⟨3 * cS, a, hC, ha, ?_⟩
  intro D κ hκ ρ hρ ε hε W hp δ hEnd V
  have hMoment := packetFour_initialMoment_le_halfCutoffEndpoint W ε (criticalHalfCutoff D).shell.dStar
    κ ρ hρ (by rw [← mul_one ((ε.val)⁻¹)]; exact (le_inv_mul_iff₀' ε.property.1).mpr hε)
  have hScale : 2 * (criticalHalfCutoff D).shell.dStar.val = infraredScale D.shell 0 := by
    change 2 * (D.shell.dStar.val / 2) = infraredScale D.shell 0
    simp only [infraredScale, pow_zero, div_one]
    ring
  rw [hScale] at hMoment
  have htransport {p q : Fin 2 → ℝ × ℝ} (L : JetKernel p) (he : p = q) :
      (@JetKernel.trim coefficientRgReferenceSampler _ (he ▸ L : JetKernel q) D.shell 0).normAt
        κ.val ρ (infraredScale D.shell 0) =
      (@JetKernel.trim coefficientRgReferenceSampler _ L D.shell 0).normAt
        κ.val ρ (infraredScale D.shell 0) := by
    subst q
    rfl
  change (@JetKernel.trim (jetF54SamplingKernel D) _ (hp ▸ W.toJetKernel : JetKernel D.shell.p) D.shell 0).normAt
    κ.val ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * cS * δ)
  rw [← coefficientRgReferenceSampler_trim, htransport W.toJetKernel hp,
    ENNReal.ofReal_mul hC.le]
  exact (hTrim κ.val κ.property.le hκ D.shell 0 (coefficientRgReferenceSampler_valid D 0)
    ρ W.fermiPoint W.toJetKernel).trans (mul_le_mul_right (hMoment.trans hEnd) _)

end TiltedIsing.Impl.RG.Packet3
