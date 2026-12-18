-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexSpatialDegree
import all TiltedIsing.Impl.RG.DensityWardComplexMergerCutoff
import all TiltedIsing.Impl.RG.DensityWardComplexTerminalFromMergers

@[expose] public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

noncomputable section

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)

/-- Complex shell prices on even representatives. The last read uses
the full retained integral at the chosen stopping scale. -/
structure ComplexWardShellDecay (N : ℕ) (R : ℕ → Field D L → ℝ≥0∞ → Prop) : Prop where
  zero : ∀ k ≤ N, R k 0 0
  step : ∀ k < N, ∀ x a, R k x a →
    R (k+1) (nativeReceivingTransfer D g L k x) (ENNReal.ofReal q * a) ∧
    ‖scalarPart (complexWardRead D g L false k 0 0 x)‖ₑ + ENNReal.ofReal q * a ≤ a
  join : ∀ k < N, ∀ x a y b, R k x a → R k y b →
    ∃ c, R (k+1) (complexWardAdvance D g L k x y 0) c ∧
      ‖scalarPart (complexWardRead D g L false k x y 0)‖ₑ +
        (c + (ENNReal.ofReal q * a) * (ENNReal.ofReal q * b)) ≤ a*b
  lastOne : ∀ x a, R N x a → ‖scalarPart (complexWardRead D g L true N 0 0 x)‖ₑ ≤ a
  lastTwo : ∀ x a y b, R N x a → R N y b →
    ‖scalarPart (complexWardRead D g L true N x y 0)‖ₑ ≤ a*b
  decompose : ∀ k < N, ∀ x a y b z c, R k x a → R k y b → R k z c →
    scalarPart (complexWardRead D g L true k x y z) = scalarPart (complexWardRead D g L false k x y z) +
      scalarPart (complexWardRead D g L true (k+1) (nativeReceivingTransfer D g L k x)
        (nativeReceivingTransfer D g L k y) (complexWardAdvance D g L k x y z))

section Shell
variable {D g L} {N : ℕ}
    {R : ℕ → Field D L → ℝ≥0∞ → Prop} (h : ComplexWardShellDecay D g L N R)
include h

theorem ComplexWardShellDecay.evolve {k n : ℕ} (hn : k+n ≤ N) {x a} (hx : R k x a) :
    R (k+n) (sourceRemainderEvolution (nativeReceivingTransfer D g L) k (k+n) x)
      (ENNReal.ofReal q ^ n * a) := by
  induction n with
  | zero => simpa only [Nat.add_zero, sourceRemainderEvolution_self, LinearMap.id_apply,
      pow_zero, one_mul] using hx
  | succ n ih =>
    rw [← Nat.add_assoc, sourceRemainderEvolution, ite_eq_left (Nat.le_add_right k n),
      LinearMap.comp_apply, pow_succ', mul_assoc]
    exact (h.step _ hn _ _ (ih (by omega))).1

theorem ComplexWardShellDecay.single {k : ℕ} (hk : k ≤ N) {x a} (hx : R k x a) :
    ‖scalarPart (complexWardRead D g L true k 0 0 x)‖ₑ ≤ a := by
  induction e : N-k generalizing k x a with
  | zero =>
    have he : k = N := by omega
    subst k
    exact h.lastOne _ _ hx
  | succ n ih =>
    have lt : k < N := by omega
    have hz := h.zero k hk
    rw [h.decompose k lt _ _ _ _ _ _ hz hz hx, map_zero, complexWardAdvance_zero_left_right]
    obtain ⟨hnext,hnow⟩ := h.step k lt _ _ hx
    exact (enorm_add_le _ _).trans ((add_le_add le_rfl
      (ih (k := k+1) lt hnext (by omega))).trans hnow)

theorem ComplexWardShellDecay.pair {k : ℕ} (hk : k ≤ N) {x a y b} (hx : R k x a) (hy : R k y b) :
    ‖scalarPart (complexWardRead D g L true k x y 0)‖ₑ ≤ a*b := by
  induction e : N-k generalizing k x a y b with
  | zero =>
    have he : k = N := by omega
    subst k
    exact h.lastTwo _ _ _ _ hx hy
  | succ n ih =>
    have lt : k < N := by omega
    have hs := complexWardRead_split D g L true (k+1) (nativeReceivingTransfer D g L k x)
      (nativeReceivingTransfer D g L k y) (complexWardAdvance D g L k x y 0) 0
    rw [add_zero] at hs
    rw [h.decompose k lt _ _ _ _ _ _ hx hy (h.zero k hk), hs, map_add]
    obtain ⟨c,hc,hnow⟩ := h.join k lt _ _ _ _ hx hy
    have hpair := ih (k := k+1) lt (h.step k lt _ _ hx).1 (h.step k lt _ _ hy).1 (by omega)
    exact (enorm_add_le _ _).trans ((add_le_add le_rfl ((enorm_add_le _ _).trans
      (add_le_add (h.single lt hc) hpair))).trans hnow)

theorem ComplexWardShellDecay.stem_le {k n : ℕ} (hn : k+n ≤ N) {x a} (hx : R k x a) :
    ‖complexWardStem D g L true n k x‖ₑ ≤ ENNReal.ofReal q ^ n * a := by
  rw [complexWardStem_eq_evolution]
  exact h.single hn (h.evolve hn hx)

theorem ComplexWardShellDecay.merger_le (j : ℕ) (n : Option ℕ)
    (hn : (match n with | none => j | some i => j+1+i) ≤ N)
    {x a y b} (hx : R 0 x a) (hy : R 0 y b) :
    ‖complexWardMerger D g L j n x y‖ₑ ≤
      ((ENNReal.ofReal q ^ (2*j) * ENNReal.ofReal q ^ n.getD 0) * a) * b := by
  have hj : j ≤ N := by
    cases n with
    | none => exact hn
    | some i => change j+1+i ≤ N at hn; omega
  let U := sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j
  have up {z d} (hz : R 0 z d) : R j (U z) (ENNReal.ofReal q ^ j * d) := by
    simpa only [zero_add] using h.evolve (n := j) (by omega) hz
  rw [two_mul, pow_add]
  cases n with
  | none =>
    simp only [complexWardMerger, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      complexWardFresh_apply, Option.getD, pow_zero, mul_one]
    exact (h.pair hj (up hx) (up hy)).trans_eq (by ac_rfl)
  | some i =>
    change j+1+i ≤ N at hn
    obtain ⟨c,hc,he⟩ := h.join j (by omega) _ _ _ _ (up hx) (up hy)
    have hle : c ≤ (ENNReal.ofReal q ^ j * a) * (ENNReal.ofReal q ^ j * b) :=
      le_trans (le_add_left (le_add_right le_rfl)) he
    simp only [complexWardMerger, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, complexWardFresh_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Algebra.linearMap_apply, complexWardStemLinear_apply, Option.getD]
    exact (h.stem_le hn hc).trans ((mul_le_mul' le_rfl hle).trans_eq (by ac_rfl))

end Shell

section Responses
variable {D g L} {N : ℕ} {R : ℕ → Field D L → ℝ≥0∞ → Prop}
  {C F : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) → ℂ}
  {f d : ℕ} {w v : ℝ≥0∞}

theorem complexStem_degree_of_shellDecay (h : ComplexWardShellDecay D g L N R) (hc : DegreeControl D L R C f w)
    (H : ℕ) (hH : H ≤ N) :
    ‖∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      C u * complexWardStem D g L true H 0 (basis _ u)‖ₑ ≤ ENNReal.ofReal q ^ H * w :=
  hc _ (complexWardStemLinear D g L H 0) (fun _ _ hx => h.stem_le (by omega) hx)

theorem complexPair_degree_of_shellDecay (h : ComplexWardShellDecay D g L N R) (hc : DegreeControl D L R C f w)
    (hf : DegreeControl D L R F d v) (j : ℕ) (n : Option ℕ)
    (hn : (match n with | none => j | some i => j+1+i) ≤ N) :
    ‖∑ t : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with t.card = d,
      F t * ∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
        C u * complexWardMerger D g L j n (basis _ u) (basis _ t)‖ₑ ≤
        ((ENNReal.ofReal q ^ (2*j) * ENNReal.ofReal q ^ n.getD 0) * w) * v := by
  let E := complexWardMerger D g L j n
  let K := ENNReal.ofReal q ^ (2*j) * ENNReal.ofReal q ^ n.getD 0
  let B := ∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f, C u • E (basis _ u)
  have hb (y b) (hy : R 0 y b) : ‖B y‖ₑ ≤ K*w*b := by
    rw [mul_right_comm]
    have hh (x a) (hx : R 0 x a) : ‖E.flip y x‖ₑ ≤ K*b*a :=
      (h.merger_le j n hn hx hy).trans_eq (mul_right_comm _ _ _)
    simpa only [B, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.flip_apply] using hc (K*b) (E.flip y) hh
  simpa only [B, E, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hf (K*w) B hb

end Responses

private theorem complexWardWordFactor_le {m : ℕ} (ω : Fin m → ℤˣ) (r : ℕ) (G Z B P : ℝ≥0∞)
    (hg : ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G)
    (hB : ‖complexWardWordFactor D g L ω 0‖ₑ * P ≤ B * Z^m) :
    ‖complexWardWordFactor D g L ω r‖ₑ * P ≤ B * (G^r * Z^m) := by
  have he : complexWardWordFactor D g L ω r =
      (g / ((packet7C3Parameters D).discriminant : ℂ))^r * complexWardWordFactor D g L ω 0 := by
    simp only [complexWardWordFactor, pow_zero, one_mul, mul_assoc]
  rw [he, enorm_mul, enorm_pow, mul_assoc]
  exact (mul_le_mul' (pow_le_pow_left' hg r) hB).trans_eq (mul_left_comm _ _ _)

/-- Complex spatial input at a period permitting a run through H. The
terminal scale and representatives are common to both types of endpoint. -/
def ComplexWardPointShellDecay [Fact (0 < (packet7InitialRadius D / 2)*L)] (κ ε : ℝ) (H : ℕ) : Prop :=
  ∃ N ≥ H, ∃ R : ℕ → Field D L → ℝ≥0∞ → Prop, ComplexWardShellDecay D g L N R ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ 2 → ∀ f : ℕ, 2 ≤ f ∧ Even f →
      ∀ β : Fin f → Bool × Bool, ∀ y : Slots f m,
        R 0 (pointWord D L β y) (ENNReal.ofReal (ε⁻¹^f) *
          referenceUV_torusSteinerWeight ((packet7InitialRadius D / 2)*L) κ y)

/-- The mixed UV degree premise with the same fugacities and field reserve. -/
theorem complexPinnedWord_stem_degree_of_pointShellDecay
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (ω : Fin 2 → ℤˣ)
    (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (G Z B : ℝ≥0∞) (κ ε A : ℝ) (hA : 0 ≤ A)
    (hside : 1 ≤ (packet7InitialRadius D / 2)*L) (H : ℕ)
    (hloc : ComplexWardPointShellDecay D g L κ ε H)
    (hg : ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    (∀ z, ‖J 1 z‖ₑ ≤ B) →
    ‖complexWardWordFactor D g L ω 0‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ) * B) ≤ ENNReal.ofReal A * Z^2 →
    ∀ r f, ‖∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      complexPinnedWord D g L hL hs top M ω S a r u * complexWardStem D g L true H 0 (basis _ u)‖ₑ ≤
        ENNReal.ofReal (A * q^H) * (G^r * Z^2 * W r 2 f) := by
  intro s T J W hb ha r f
  obtain ⟨N,hN,R,h,hr⟩ := hloc
  let P := (∫⁻ z, ‖J 0 z‖ₑ) * B
  have hJ : Continuous (J 0) := packet7C3WardSpatialProfile_continuous _ _ _
  have hc := complexDegreeControl_of_pointWord D g L hL hs top M ω S a R r f G Z (ENNReal.ofReal A)
    P κ ε hside (complexWardWordFactor_le D g L ω r G Z (ENNReal.ofReal A) P hg ha)
    (profileProduct_two T J hJ.measurable B hb) (hr 2 (by decide) le_rfl f)
  have hq : 0 < q := two_rpow_neg_pos _
  rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_pow hq.le,
    mul_comm (ENNReal.ofReal A), mul_assoc]
  exact complexStem_degree_of_shellDecay h hc H hN

/-- The two singletons share the same run through the prescribed depth. -/
theorem complexPinnedWord_pair_degree_of_pointShellDecay
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (ω : Fin 2 → ℤˣ)
    (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (G Z : ℝ≥0∞) (B : Fin 2 → ℝ≥0∞) (κ ε : ℝ)
    (hside : 1 ≤ (packet7InitialRadius D / 2)*L) (j : ℕ) (n : Option ℕ)
    (hloc : ComplexWardPointShellDecay D g L κ ε (match n with | none => j | some k => j+1+k))
    (hg : ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    let C i := complexPinnedWord D g L hL hs top M (fun _ : Fin 1 => ω i) (fun _ => S i) (fun _ => a i)
    (∀ i, ‖complexWardWordFactor D g L (fun _ : Fin 1 => ω i) 0‖ₑ * (∫⁻ z, ‖J i z‖ₑ) ≤ B i * Z^1) →
    ∀ r f l d, ‖∑ v : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with v.card = d,
      C 1 l v * ∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
        C 0 r u * complexWardMerger D g L j n (basis _ u) (basis _ v)‖ₑ ≤
      ((B 0 * B 1 * (ENNReal.ofReal q ^ (2*j) * ENNReal.ofReal q ^ n.getD 0)) *
        (G^r * Z^1 * W r 1 f)) * (G^l * Z^1 * W l 1 d) := by
  intro s T J W C hB r f l d
  obtain ⟨N,hN,R,h,hr⟩ := hloc
  have hc (i : Fin 2) (p e : ℕ) :
      DegreeControl D L R (C i p) e (B i * (G^p * Z^1 * W p 1 e)) := by
    apply complexDegreeControl_of_pointWord D g L hL hs top M (fun _ : Fin 1 => ω i)
      (fun _ => S i) (fun _ => a i) R p e G Z (B i) (∫⁻ z, ‖J i z‖ₑ) κ ε hside
    · exact complexWardWordFactor_le D g L (fun _ : Fin 1 => ω i) p G Z _ _ hg (hB i)
    · intro x
      exact (profileProduct_one T (fun _ => J i) x).le
    · exact hr 1 le_rfl (by decide) e
  exact (complexPair_degree_of_shellDecay h (hc 0 r f) (hc 1 l d) j n hN).trans_eq (by ac_rfl)

end
end TiltedIsing.Impl.RG.Weak51.WardMerger
