-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1MarkedSums
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
public import TiltedIsing.Impl.RG.JetKernelTreeMarkedReadout
public import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import Mathlib.Tactic

/-! # One-step mass propagation for the differentiated W1 flow -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private noncomputable def markedMassUnitSlot (t : ℕ) (i v : Fin (t + 2)) :
    JetKernelTreeMarkedSlotIndex Unit Unit i v := by
  unfold JetKernelTreeMarkedSlotIndex
  split <;> exact ()

private noncomputable def markedMassIndexToRoot {p : Fin 2 → ℝ × ℝ}
    (A : JetKernelIntegration p) (k : ℕ) : MarkIx A k →
      JetKernelTreeMarkedRootIndex A k Unit Unit
  | .inl a => .inl (a, ())
  | .inr ⟨t, a, i⟩ =>
      .inr ⟨t, i, a, fun v => markedMassUnitSlot t i v⟩

private theorem markedMassIndexToRoot_injective {p : Fin 2 → ℝ × ℝ}
    (A : JetKernelIntegration p) (k : ℕ) :
    Function.Injective (markedMassIndexToRoot A k) := by
  intro x y hxy
  cases x with
  | inl a =>
      cases y with
      | inl b => cases Sum.inl.inj hxy; rfl
      | inr z => cases hxy
  | inr x' =>
      rcases x' with ⟨t, a, i⟩
      cases y with
      | inl b => cases hxy
      | inr y' =>
          rcases y' with ⟨t', a', i'⟩
          cases Sum.inr.inj hxy
          rfl

private theorem markedMass_normalize_one {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) : K.normalize (1 : ℂ) = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

private theorem markedMass_term_eq_root {p : Fin 2 → ℝ × ℝ}
    (A : JetKernelIntegration p) (k : ℕ) (V J : JetKernel p)
    (i : MarkIx A k) :
    markedTerm A k V J i =
      jetKernelTreeMarkedRootTerm A k (fun _ : Unit => V) (fun _ : Unit => J) 1
        (markedMassIndexToRoot A k i) := by
  cases i with
  | inl a =>
      change A.self k a J = (A.self k a J).normalize 1
      exact (markedMass_normalize_one _).symm
  | inr z =>
      rcases z with ⟨t, a, i⟩
      have hslots :
          (fun v : Fin (t + 2) =>
            jetKernelTreeMarkedSlot (fun _ : Unit => V) (fun _ : Unit => J)
              i v (markedMassUnitSlot t i v)) =
          (fun v => if v = i then J else V) := by
        funext v
        by_cases hv : v = i
        · subst v
          simp [jetKernelTreeMarkedSlot]
        · simp [jetKernelTreeMarkedSlot, hv]
      change (A.branching k (t + 2) a (fun v => if v = i then J else V)).smul
          ((Nat.factorial (t + 2) : ℂ)⁻¹) =
        ((A.branching k (t + 2) a
          (fun v => jetKernelTreeMarkedSlot (fun _ : Unit => V) (fun _ : Unit => J)
            i v (markedMassUnitSlot t i v))).smul
          ((Nat.factorial (t + 2) : ℂ)⁻¹)).normalize 1
      rw [hslots, markedMass_normalize_one]

/-- The complete differentiated one-step family has finite next-scale mass
from the actual ordinary and marked input masses. This is the mass form of
the coefficient summability estimate used by `MarkedSums`. -/
theorem markedTerm_sum_normAt_lt_top_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (A : JetKernelIntegration p) (k : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ)
    (hA : A.OneStepEstimate k κ ρ s c₁ cΓ Cs ε 1)
    (hε : 0 ≤ ε)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (V J : JetKernel p) (x m : ℝ) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hCs : 0 ≤ Cs)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hJ : J.normAt κ ρ s ≤ ENNReal.ofReal m)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (∑' i : MarkIx A k, (markedTerm A k V J i).normAt κ ρ (s / 2)) < ⊤ := by
  let R := jetKernelTreeMarkedRootTerm A k (fun _ : Unit => V)
    (fun _ : Unit => J) (1 : ℂ)
  have hPre : (∑' t, (R t).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 +
        4 * (c₁ / cΓ) * x) * m) := by
    simpa only [R, tsum_fintype, one_mul] using
      (jetKernelTreeMarkedRootTerm_sum_pretrimNorm_le A k κ ρ s c₁ cΓ Cs ε 1
        hA (by simpa using hε) hreserve (fun _ : Unit => V) (fun _ : Unit => J)
        x m hx hm hCs (by simpa using hV) (by simpa using hJ) hlam hsmall)
  have hPreTop : (∑' t, (R t).pretrimNorm κ ρ s) < ⊤ :=
    lt_of_le_of_lt hPre ENNReal.ofReal_lt_top
  have hRoot : (∑' t, (R t).normAt κ ρ (s / 2)) < ⊤ :=
    jetKernelTree_sum_normAt_half_lt_top_of_pretrim R κ ρ s hκ hs.le hPreTop
  have hMap : (∑' i : MarkIx A k,
      (R (markedMassIndexToRoot A k i)).normAt κ ρ (s / 2)) ≤
        ∑' t, (R t).normAt κ ρ (s / 2) :=
    ENNReal.tsum_comp_le_tsum_of_injective
      (f := markedMassIndexToRoot A k) (markedMassIndexToRoot_injective A k)
      (fun t => (R t).normAt κ ρ (s / 2))
  have hTerms : (∑' i : MarkIx A k,
      (markedTerm A k V J i).normAt κ ρ (s / 2)) < ⊤ := by
    have hEq : (fun i : MarkIx A k =>
        (markedTerm A k V J i).normAt κ ρ (s / 2)) =
        (fun i => (R (markedMassIndexToRoot A k i)).normAt κ ρ (s / 2)) := by
      funext i
      exact congrArg (fun K : JetKernel p => K.normAt κ ρ (s / 2))
        (markedMass_term_eq_root A k V J i)
    rw [hEq]
    exact lt_of_le_of_lt hMap hRoot
  exact hTerms

/-- One differentiated integration step followed by the next divisor
normalization preserves finite marked mass when the divisor loss is paid by
the larger incoming degree price. -/
theorem markedFlow_succ_normalized_finiteAt_of_oneStepMasses
    [JetSamplingKernel]
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ) (k : ℕ)
    (κ ρ R c₁ cΓ Cs ε x m : ℝ)
    (hR : 1 ≤ R) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hs : 0 < infraredScale G.shell k)
    (hDiv : ‖(nativeDivisor G g (k + 1))⁻¹‖ ≤ R)
    (hε : 0 ≤ ε)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / (ρ * R)) ≤ 1)
    (hCs : 0 ≤ Cs) (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hA : (sourceRGIntegration G
      (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)).OneStepEstimate
        k κ (ρ * R) (infraredScale G.shell k) c₁ cΓ Cs ε 1)
    (hV : (bulk G ν g k).normAt κ (ρ * R) (infraredScale G.shell k) ≤ ENNReal.ofReal x)
    (hJ : ((markedFlow G ν S g w k).normalize (nativeDivisor G g k)).normAt
      κ (ρ * R) (infraredScale G.shell k) ≤ ENNReal.ofReal m)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    ((markedFlow G ν S g w (k + 1)).normalize (nativeDivisor G g (k + 1))).FiniteAt
      κ ρ (infraredScale G.shell (k + 1)) := by
  let K := sourceRGIntegration G
    (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)
  let V := bulk G ν g k
  let J := (markedFlow G ν S g w k).normalize (nativeDivisor G g k)
  let s := infraredScale G.shell k
  have hs' : infraredScale G.shell (k + 1) = s / 2 := by
    simp only [s, infraredScale_succ]
  have hTerms : (∑' i : MarkIx K k, (markedTerm K k V J i).normAt
      κ (ρ * R) (s / 2)) < ⊤ :=
    markedTerm_sum_normAt_lt_top_of_oneStepNormEstimate K k κ (ρ * R) s c₁ cΓ Cs ε
      hA hε hreserve hκ (mul_pos hρ (by linarith)) hs V J x m hx hm hCs hV hJ hlam hsmall
  have hJtop : J.normAt κ (ρ * R) s < ⊤ := lt_of_le_of_lt hJ ENNReal.ofReal_lt_top
  have hJpre : J.pretrimNorm κ (ρ * R) s < ⊤ := by
    exact (J.pretrimNorm_le_twice_normAt κ (ρ * R) s
      (mul_pos hρ (by linarith)) hs).trans_lt
        (ENNReal.mul_lt_top (by norm_num) hJtop)
  have hJhalf : J.normAt κ (ρ * R) (s / 2) < ⊤ :=
    lt_of_le_of_lt (J.normAt_half_le_pretrimNorm κ (ρ * R) s hκ hs.le) hJpre
  have hSeries : (JetKernel.tsum (fun i => markedTerm K k V J i)).normAt
      κ (ρ * R) (s / 2) < ⊤ := by
    exact lt_of_le_of_lt (JetKernel.tsum_normAt_le
      (fun i : MarkIx K k => markedTerm K k V J i) κ (ρ * R) (s / 2)) hTerms
  have hRaw : (J.add (JetKernel.tsum (fun i => markedTerm K k V J i))).normAt
      κ (ρ * R) (s / 2) < ⊤ :=
    (JetKernel.add_normAt_le J _ κ (ρ * R) (s / 2) (by positivity)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hJhalf, hSeries⟩)
  let next := (J.add (JetKernel.tsum (fun i => markedTerm K k V J i))).normalize
    (nativeDivisor G g (k + 1))
  have hNorm : next.normAt κ ρ (s / 2) < ⊤ := by
    have hprice := TiltedIsing.Impl.RG.Packet3.normalize_normAt_le_of_degree_reserve
      (κ := κ) (b := ρ) (s := s / 2) (R := R)
      (J.add (JetKernel.tsum (fun i => markedTerm K k V J i)))
      (nativeDivisor G g (k + 1)) hρ.le (by positivity) hR hDiv
    exact lt_of_le_of_lt hprice hRaw
  rw [hs']
  change ((markedFlow G ν S g w (k + 1)).normalize
    (nativeDivisor G g (k + 1))).normAt κ ρ (s / 2) < ⊤
  simpa only [markedFlow, next, K, V, J] using hNorm

private theorem markedMass_le_ofReal_toReal_add_one {x : ENNReal} (hx : x < ⊤) :
    x ≤ ENNReal.ofReal (x.toReal + 1) := by
  have heq : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal hx.ne
  have hxnonneg : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  calc
    x = ENNReal.ofReal x.toReal := heq.symm
    _ ≤ ENNReal.ofReal (x.toReal + 1) :=
      ENNReal.ofReal_le_ofReal (by linarith)

/-- A finite normalized marked seed propagates through a finite prefix when
the ordinary input masses and the divisor losses are paid along a descending
degree-price schedule. The marked mass at intermediate scales is generated
by the recurrence, rather than supplied independently at every depth. -/
theorem markedFlow_finiteAt_prefix_of_priceSchedule
    [JetSamplingKernel]
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ) (N : ℕ)
    (κ R c₁ cΓ Cs ε : ℝ) (price x : ℕ → ℝ)
    (hR : 1 ≤ R) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hCs : 0 ≤ Cs)
    (hρ : ∀ k ≤ N, 0 < price k)
    (hprice : ∀ k < N, price k = price (k + 1) * R)
    (hinit : ((markedFlow G ν S g w 0).normalize (nativeDivisor G g 0)).FiniteAt
      κ (price 0) (infraredScale G.shell 0))
    (hDiv : ∀ k < N, ‖(nativeDivisor G g (k + 1))⁻¹‖ ≤ R)
    (hA : ∀ k < N,
      (sourceRGIntegration G
        (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)).OneStepEstimate
          k κ (price k) (infraredScale G.shell k) c₁ cΓ Cs ε 1)
    (hV : ∀ k ≤ N,
      (bulk G ν g k).normAt κ (price k) (infraredScale G.shell k) ≤
        ENNReal.ofReal (x k))
    (hx : ∀ k ≤ N, 0 ≤ x k)
    (hreserve : ∀ k < N,
      (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
        4 * (Real.sqrt cΓ / price k) ≤ 1)
    (hlam : 0 ≤ c₁ / cΓ)
    (hsmall : ∀ k ≤ N, (c₁ / cΓ) * x k ≤ 1) :
    ∀ k ≤ N,
      ((markedFlow G ν S g w k).normalize (nativeDivisor G g k)).FiniteAt
        κ (price k) (infraredScale G.shell k) := by
  have hrec : ∀ k, k ≤ N →
      ((markedFlow G ν S g w k).normalize (nativeDivisor G g k)).FiniteAt
        κ (price k) (infraredScale G.shell k) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact hinit
    | succ k ih =>
        intro hk
        have hklt : k < N := Nat.lt_of_succ_le hk
        have hprev := ih (Nat.le_of_lt hklt)
        let J := (markedFlow G ν S g w k).normalize (nativeDivisor G g k)
        have hJtop : J.normAt κ (price k) (infraredScale G.shell k) < ⊤ := hprev
        have hm : 0 ≤ (J.normAt κ (price k) (infraredScale G.shell k)).toReal + 1 :=
          by positivity
        have hJ : J.normAt κ (price k) (infraredScale G.shell k) ≤
            ENNReal.ofReal ((J.normAt κ (price k) (infraredScale G.shell k)).toReal + 1) :=
          markedMass_le_ofReal_toReal_add_one hJtop
        have hA' : (sourceRGIntegration G
            (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)).OneStepEstimate
              k κ (price (k + 1) * R) (infraredScale G.shell k) c₁ cΓ Cs ε 1 := by
          simpa only [hprice k hklt] using hA k hklt
        have hV' : (bulk G ν g k).normAt κ (price (k + 1) * R)
            (infraredScale G.shell k) ≤ ENNReal.ofReal (x k) := by
          simpa only [hprice k hklt] using hV k (Nat.le_of_lt hklt)
        have hJ' : J.normAt κ (price (k + 1) * R) (infraredScale G.shell k) ≤
            ENNReal.ofReal ((J.normAt κ (price k) (infraredScale G.shell k)).toReal + 1) := by
          simpa only [hprice k hklt] using hJ
        have hreserve' :
            (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
              4 * (Real.sqrt cΓ / (price (k + 1) * R)) ≤ 1 := by
          simpa only [hprice k hklt] using hreserve k hklt
        exact markedFlow_succ_normalized_finiteAt_of_oneStepMasses
          G ν S g w k κ (price (k + 1)) R c₁ cΓ Cs ε (x k)
          ((J.normAt κ (price k) (infraredScale G.shell k)).toReal + 1)
          hR (hρ (k + 1) (Nat.succ_le_of_lt hklt)) hκ
          (div_pos G.shell.dStar.property (by positivity)) (hDiv k hklt) hε hreserve'
          hCs (hx k (Nat.le_of_lt hklt)) hm hA' hV'
          (by simpa only [J] using hJ') hlam (hsmall k (Nat.le_of_lt hklt))
  intro k hk
  exact hrec k hk

/-- Actual W1 summability follows from one initial marked mass, ordinary
input masses along a price schedule, and the selected source-shell bounds.
The price schedule pays the divisor at each step; its lower endpoint is the
price used by `MarkedSums`. -/
theorem markedSums_of_initialMass_priceSchedule_and_shellBounds
    [JetSamplingKernel]
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ) (N : ℕ)
    (κ ρ R c₁ cΓ : ℝ) (price x : ℕ → ℝ)
    (hR : 1 ≤ R) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hρPrice : ∀ k ≤ N, 0 < price k)
    (hprice : ∀ k < N, price k = price (k + 1) * R)
    (hbase : ∀ k ≤ N, ρ ≤ price k)
    (hinit : ((markedFlow G ν S g w 0).normalize (nativeDivisor G g 0)).FiniteAt
      κ (price 0) (infraredScale G.shell 0))
    (hDiv : ∀ k < N, ‖(nativeDivisor G g (k + 1))⁻¹‖ ≤ R)
    (hShell : ∀ k ≤ N,
      SourceRGShellBounds G k κ c₁ cΓ
        (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true k))
    (hV : ∀ k ≤ N,
      (bulk G ν g k).normAt κ (price k) (infraredScale G.shell k) ≤
        ENNReal.ofReal (x k))
    (hx : ∀ k ≤ N, 0 ≤ x k)
    (hreservePrice : ∀ k < N,
      (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
        4 * (Real.sqrt cΓ / price k) ≤ 1)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hlam : 0 ≤ c₁ / cΓ)
    (hsmall : ∀ k ≤ N, (c₁ / cΓ) * x k ≤ 1) :
    MarkedSums G ν S g w N := by
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hstep : ∀ k < N,
      (sourceRGIntegration G
        (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true)).OneStepEstimate
          k κ (price k) (infraredScale G.shell k) c₁ cΓ jetKernelOneStepSelfConstant 0 1 := by
    intro k hk
    exact packet7W1_oneStepEstimate_of_sourceRGShellBounds G
      (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true) k
      (hρPrice k (Nat.le_of_lt hk)) (hShell k (Nat.le_of_lt hk))
  have hFlow := markedFlow_finiteAt_prefix_of_priceSchedule G ν S g w N κ R
    c₁ cΓ jetKernelOneStepSelfConstant 0 price x hR hκ (by norm_num) hCs
    hρPrice hprice hinit hDiv hstep
    hV hx hreservePrice hlam hsmall
  let m : ℕ → ℝ := fun k =>
    (((markedFlow G ν S g w k).normalize (nativeDivisor G g k)).normAt
      κ ρ (infraredScale G.shell k)).toReal + 1
  have hm : ∀ k ≤ N, 0 ≤ m k := by
    intro k hk
    dsimp [m]
    positivity
  have hmassBase : ∀ k ≤ N,
      ((markedFlow G ν S g w k).normalize (nativeDivisor G g k)).normAt
        κ ρ (infraredScale G.shell k) < ⊤ := by
    intro k hk
    let J := (markedFlow G ν S g w k).normalize (nativeDivisor G g k)
    have hs : 0 < infraredScale G.shell k :=
      div_pos G.shell.dStar.property (by positivity)
    have hmono : J.normAt κ ρ (infraredScale G.shell k) ≤
        J.normAt κ (price k) (infraredScale G.shell k) :=
      Packet3.item4_normAt_le_of_weights J (κ := κ) (κ' := κ) (b := ρ)
        (b' := price k) (s := infraredScale G.shell k) le_rfl hρ.le
        (hbase k hk) hs
    exact lt_of_le_of_lt hmono (hFlow k hk)
  have hM : ∀ k < Nat.succ N,
      (∑' _ : Unit,
        ((markedFlow G ν S g w k).normalize (nativeDivisor G g k)).normAt
          κ ρ (infraredScale G.shell k)) ≤ ENNReal.ofReal (m k) := by
    intro k hk
    have hkN : k ≤ N := Nat.le_of_lt_succ hk
    have htop := hmassBase k hkN
    have hpoint := markedMass_le_ofReal_toReal_add_one htop
    simpa [m] using hpoint
  have hVbase : ∀ k < Nat.succ N,
      (∑' _ : Unit, (bulk G ν g k).normAt κ ρ (infraredScale G.shell k)) ≤
        ENNReal.ofReal (x k) := by
    intro k hk
    have hkN : k ≤ N := Nat.le_of_lt_succ hk
    have hs : 0 < infraredScale G.shell k :=
      div_pos G.shell.dStar.property (by positivity)
    have hmono : (bulk G ν g k).normAt κ ρ (infraredScale G.shell k) ≤
        (bulk G ν g k).normAt κ (price k) (infraredScale G.shell k) :=
      Packet3.item4_normAt_le_of_weights (bulk G ν g k) (κ := κ) (κ' := κ)
        (b := ρ) (b' := price k) (s := infraredScale G.shell k) le_rfl hρ.le
        (hbase k hkN) hs
    have hpoint := hmono.trans (hV k hkN)
    simpa using hpoint
  have hShell' : ∀ k < Nat.succ N,
      SourceRGShellBounds G k κ c₁ cΓ
        (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true k) := by
    intro k hk
    exact hShell k (Nat.le_of_lt_succ hk)
  have hsmall' : ∀ k < Nat.succ N, (c₁ / cΓ) * x k ≤ 1 := by
    intro k hk
    exact hsmall k (Nat.le_of_lt_succ hk)
  exact markedSums_of_selectedSourceShellBounds_and_actualInputMasses
    G ν S g w N κ ρ c₁ cΓ hreserve hκ hρ x m
    (fun k hk => ⟨hx k (Nat.le_of_lt_succ hk), hm k (Nat.le_of_lt_succ hk)⟩)
    hlam hShell' hVbase hM hsmall'

end TiltedIsing.Impl.Reference.Packet7R1
