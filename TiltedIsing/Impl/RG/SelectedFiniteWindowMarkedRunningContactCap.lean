-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRunningContacts
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedFirstSuccessor
public import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
public import TiltedIsing.Impl.Reference.HalfRate
import Mathlib.Tactic

/-! # The signed marked-contact cap on a cutoff-first tail -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1
open TiltedIsing.Impl.Grassmann

/-- The same multiplier normalization bounds forward density growth on
the strict native disc, with one rate for every shell. -/
theorem complexHalfRate_norm_le_forward
    {ι : Type*} {q : ι → ℂ → ℕ → ℂ} {r C : ℝ} {rho : ι → ℂ → ℂ}
    (h : ComplexHalfRateOn q r C rho) (i : ι) {g : ℂ}
    (hg : g ∈ Metric.ball (0 : ℂ) r) (hsmall : C * ‖g‖ ≤ 1/200) (j : ℕ) :
    ‖q i g j‖ ≤ (201/200 : ℝ)^(j+2) := by
  obtain ⟨-, -, -, hD⟩ := h i
  obtain ⟨-, -, hρ, b, -, hb, e, he⟩ := hD g hg
  have hNear (x : ℂ) (hx : ‖x - 1‖ ≤ 1/200) : ‖x‖ ≤ 201/200 := by
    have h := norm_add_le (x - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hCg : 0 ≤ C * ‖g‖ := by
    have hh := (norm_nonneg _).trans (he 0).2
    simpa only [pow_zero, mul_one] using hh
  have hd : decay (1/2) ^ j ≤ 1 :=
    pow_le_one₀ (decay_pos _).le (decay_lt_one (by norm_num)).le
  have hE := ((he j).2.trans (mul_le_of_le_one_right hCg hd)).trans hsmall
  have hj : ‖(1 : ℂ) + e j‖ ≤ 201/200 := by
    have h := norm_add_le (1 : ℂ) (e j)
    rw [norm_one] at h
    linarith
  rw [(he j).1, norm_mul, norm_mul, norm_pow, pow_add]
  calc
    _ ≤ (201/200 : ℝ) * (201/200 : ℝ)^j * (201/200 : ℝ) := by
      gcongr
      · exact hNear b (hb.trans hsmall)
      · exact hNear _ (hρ.trans hsmall)
    _ = _ := by ring

/-- One depth-independent density weight pays the native restored atom.
The constant uses the initial density in the same calibrated field units. -/
theorem nativePositionMarkedContact_densityWeighted_le_of_halfRate
    {r C : ℝ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (b : ℂ)
    {rho : Unit → ℂ → ℂ}
    (h : ComplexHalfRateOn (fun _ x j => packet7C3ComplexDensity D x j w) r C rho)
    (hg : g ∈ Metric.ball (0 : ℂ) r) (hsmall : C * ‖g‖ ≤ 1/200)
    (hseed : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (δ ρ : ℝ) (hδ : 0 ≤ δ) (j : ℕ) (hDiv : ‖nativeDivisor D g j‖ ≤ 201/200) :
    let seed := b * packet7C3ComplexOutgoingDensity D g 0 w /
      (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)
    ENNReal.ofReal (δ / (201/200 : ℝ)^j) *
        (ENNReal.ofReal (ρ^2) * ‖b * nativePositionMarkedContactAmplitude D g w j‖ₑ) ≤
      ENNReal.ofReal (δ * ρ^2 * ((201/200 : ℝ)^3 * ‖seed‖)) := by
  intro seed
  let γ : ℝ := 201/200
  have hγ : 0 < γ := by norm_num [γ]
  have hq : ‖packet7C3ComplexDensity D g j w‖ ≤ γ^(j+2) :=
    complexHalfRate_norm_le_forward h () hg hsmall j
  have hOut : packet7C3ComplexOutgoingDensity D g j w =
      packet7C3ComplexDensity D g j w * packet7C3ComplexOutgoingDensity D g 0 w := by
    rw [packet7C3ComplexDensity, div_mul_cancel₀ _ hseed]
  have hs : b * nativePositionMarkedContactAmplitude D g w j =
      (nativeDivisor D g j * packet7C3ComplexDensity D g j w) * seed := by
    unfold nativePositionMarkedContactAmplitude
    rw [hOut]
    dsimp only [seed]
    simp only [div_eq_mul_inv]
    ring
  have hb : ‖b * nativePositionMarkedContactAmplitude D g w j‖ ≤ γ^(j+3) * ‖seed‖ := by
    rw [hs, norm_mul, norm_mul, show j+3 = (j+2)+1 by rfl, pow_succ, mul_comm (γ^(j+2)) γ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hDiv hq (norm_nonneg _) hγ.le) (norm_nonneg _)
  have hd : 0 ≤ δ / γ^j := div_nonneg hδ (pow_nonneg hγ.le _)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg ρ), ← ENNReal.ofReal_mul hd]
  apply ENNReal.ofReal_le_ofReal
  calc
    (δ / γ^j) * (ρ^2 * ‖b * nativePositionMarkedContactAmplitude D g w j‖)
        ≤ (δ / γ^j) * (ρ^2 * (γ^(j+3) * ‖seed‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg ρ)) hd
    _ = _ := by
      rw [pow_add]
      field_simp [ne_of_gt hγ] <;> ring
/-- Strict slack in the native marked contact mass gives a torus cap on
the signed aggregate of restored atoms on a cutoff-first tail.
The coefficient already carries its outgoing field conversion. -/
theorem nativePositionMarkedContactMass_eventually_le_of_iteratedAmplitudes
    {ι : Type*} {χ : Type*} (l : Filter ι) (k : Filter χ)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (T : ι → ℝ) (κ ρ R : ℝ) (hR : 0 < R) (hT : ∀ x, 0 < R*T x)
    (a : ι → χ → NativePositionLocalLabel 1 → ℂ)
    (b : ι → NativePositionLocalLabel 1 → ℂ) (cal : ℂ) (d cap : ℝ≥0∞) (hd : d ≠ ⊤)
    (hcap : d * (ENNReal.ofReal (ρ^2) * ‖cal * nativePositionMarkedContactAmplitude D g w j‖ₑ) < cap)
    (hcut : ∀ᶠ x in l, ∀ p, Tendsto (fun y => a x y p) k (𝓝 (b x p)))
    (hperiod : ∀ p, Tendsto (fun x => b x p) l (𝓝 (cal * nativePositionPrescribedMarkedContacts D g w j p))) :
    ∀ᶠ x in l, ∀ᶠ y in k,
      haveI : Fact (0 < R*T x) := ⟨hT x⟩
      let labels := nativePositionLocalWordLabels
      d * nativeJetFamilyMass (m := 1) (labels.degree 1) (T x) κ ρ R R (labels.directions 1)
        (fun p => VectorMeasure.dirac 0 (a x y p)) ≤ cap := by
  classical
  let labels := nativePositionLocalWordLabels
  let mass (v : NativePositionLocalLabel 1 → ℂ) :=
    ∑ p, ENNReal.ofReal (nativeJetContactWeight 1 ρ R (labels.directions 1 p)) * ‖v p‖ₑ
  have hw (p : NativePositionLocalLabel 1) :
      nativeJetContactWeight 1 ρ R (labels.directions 1 p) = ρ^2 := by
    change max 0 (ρ^2 * (Real.sqrt R)^2 * R^(ordinaryJetOrder (fun _ : Fin 2 => []) + 1) / R^2) =
      ρ^2
    simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, zero_add, pow_one,
      Real.sq_sqrt hR.le]
    rw [show ρ^2 * R * R / R^2 = ρ^2 from by field_simp, max_eq_right (sq_nonneg ρ)]
  let p₀ : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
  have heq : mass (fun p => cal * nativePositionPrescribedMarkedContacts D g w j p) =
      ENNReal.ofReal (ρ^2) * ‖cal * nativePositionMarkedContactAmplitude D g w j‖ₑ := by
    unfold mass
    simp only [hw]
    rw [Finset.sum_eq_single p₀]
    · have hCenter : nativePositionPrescribedMarkedContacts D g w j p₀ =
          nativePositionMarkedContactAmplitude D g w j := by
        simp only [p₀, nativePositionPrescribedMarkedContacts, nativePositionMarkedContactAmplitude]
        split
        · rfl
        · rename_i hne
          exact (hne rfl).elim
      rw [hCenter]
    · intro p _ hp
      have hp' : p ≠ nativePositionLocalPairColors (decide (w = 1)) := hp
      simp [nativePositionPrescribedMarkedContacts, hp']
    · simp
  have hOuterLim : Tendsto (fun x => mass (b x)) l
      (𝓝 (mass (fun p => cal * nativePositionPrescribedMarkedContacts D g w j p))) :=
    tendsto_finsetSum Finset.univ fun p _ =>
      ENNReal.Tendsto.const_mul (hperiod p).enorm (Or.inr ENNReal.ofReal_ne_top)
  have hOuter := (ENNReal.Tendsto.const_mul hOuterLim (Or.inr hd)).eventually_lt_const
    (by rw [heq]; exact hcap)
  filter_upwards [hcut, hOuter] with x hx hbx
  have hInnerLim : Tendsto (fun y => mass (a x y)) k (𝓝 (mass (b x))) :=
    tendsto_finsetSum Finset.univ fun p _ =>
      ENNReal.Tendsto.const_mul (hx p).enorm (Or.inr ENNReal.ofReal_ne_top)
  have hInner := ENNReal.Tendsto.const_mul hInnerLim (Or.inr hd)
  filter_upwards [hInner.eventually_lt_const hbx] with y hy
  haveI : Fact (0 < R*T x) := ⟨hT x⟩
  change d * nativeJetFamilyMass (m := 1) (labels.degree 1) (T x) κ ρ R R (labels.directions 1)
    (fun p => VectorMeasure.dirac 0 (a x y p)) ≤ cap
  have ht : nativeJetFamilyMass (m := 1) (labels.degree 1) (T x) κ ρ R R (labels.directions 1)
      (fun p => VectorMeasure.dirac 0 (a x y p)) = mass (a x y) := by
    unfold nativeJetFamilyMass mass
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [nativeJetMass_dirac_contact ⟨.inl ⟨0, labels.positive 1 p⟩⟩]
    rw [nativeJetContactWeight, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  rw [ht]
  exact hy.le

/-- The signed one-mark Taylor contact from a grouped cut at its actual
outgoing ratio. The ordered source slot belongs to the given allocation. -/
@[expose] noncomputable def finiteWindowGroupedMarkedRestoredTerm
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (l : NativePositionLocalLabel 1)
    (p : Σ r : ℕ, FiniteWindowFirstCutIndex r) : ℂ :=
  let T := packet7InitialRadius w.D/2*w.L
  let R := ((2 : ℝ)^j)⁻¹
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  haveI : Fact (0 < T) := ⟨hT⟩
  haveI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let K := finiteWindowGroupedCut p.2.2.1 p.2.2.2
  let dirs := fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2
  let ν := finiteWindowGroupedCutMeasure w g j U col (fun _ => p.2.1) p.2.2.1 p.2.2.2
  nativePositionContactAmplitude (K.trim dirs (nativePositionSourceDegree_le 1))
    (nativePositionTrimGeometryT T R hR) K.colors (1 + zAt w g (j+1)) ν l

/-- The restored atom at an ordered marked label sums all of its signed
Taylor contributions, including uncontracted, unary and connected cuts. -/
@[expose] noncomputable def finiteWindowGroupedMarkedRestoredAmplitude
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (l : NativePositionLocalLabel 1) : ℂ :=
  ∑' p, finiteWindowGroupedMarkedRestoredTerm w g j U col l p

/-- A common summable price passes the individual marked contact limits
to the signed amplitude of the restored atom. -/
theorem finiteWindowGroupedMarkedContact_tendsto_of_cutAmplitudes
    {ι : Type*} (l : Filter ι) (w : ι → Window) (g : ℝ) (j : ℕ)
    (U : ι → SelectedPlaneWords) (col : Fin 1 → Fin 3) (lab : NativePositionLocalLabel 1)
    (v : (Σ r : ℕ, FiniteWindowFirstCutIndex r) → ℂ)
    (e : (Σ r : ℕ, FiniteWindowFirstCutIndex r) → ℝ≥0∞)
    (hE : (∑' p, e p) ≠ ⊤)
    (hBound : ∀ᶠ x in l, ∀ p,
      ‖finiteWindowGroupedMarkedRestoredTerm (w x) g j (U x) col lab p‖ₑ ≤ e p)
    (hLimit : ∀ p, Tendsto (fun x => finiteWindowGroupedMarkedRestoredTerm (w x) g j (U x) col lab p)
      l (𝓝 (v p))) :
    Tendsto (fun x => finiteWindowGroupedMarkedRestoredAmplitude (w x) g j (U x) col lab) l
      (𝓝 (∑' p, v p)) :=
  tendsto_tsum_of_enorm_le_envelope _ v e hE hBound hLimit

/-- The grouped one-mark batch has its restored-contact cap on the same
cutoff-first tail as the signed aggregate contact limits. -/
theorem finiteWindowGroupedMarkedContactMass_eventually_le_of_iteratedAmplitudes
    (D : AdaptedInfraredCutoffData) (g : ℝ) (w : ℤˣ) (j : ℕ) (κ ρ : ℝ)
    (U : {L : ℝ // 0 < L} → ℕ → SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (a : {L : ℝ // 0 < L} → NativePositionLocalLabel 1 → ℂ)
    (cal : ℂ) (d cap : ℝ≥0∞) (hd : d ≠ ⊤)
    (hcap : d * (ENNReal.ofReal (ρ^2) *
      ‖cal * nativePositionMarkedContactAmplitude D g w (j+1)‖ₑ) < cap) :
    let Side := {L : ℝ // 0 < L}
    let l : Filter Side := comap Subtype.val atTop
    let win (L : Side) (N : ℕ) : Window := ⟨D,L.val,L.property,N⟩
    let A (L : Side) (N : ℕ) := finiteWindowGroupedMarkedRestoredAmplitude (win L N) g j (U L N) col
    let T (L : Side) := packet7InitialRadius D/2*L.val
    let R := ((2 : ℝ)^j)⁻¹/2
    (∀ᶠ L in l, ∀ p, Tendsto (fun N => A L N p) atTop (𝓝 (a L p))) →
    (∀ p, Tendsto (fun L => a L p) l
      (𝓝 (cal * nativePositionPrescribedMarkedContacts D g w (j+1) p))) →
    ∀ᶠ L in l, ∀ᶠ N in atTop,
      haveI : Fact (0 < R*T L) := ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      let labels := nativePositionLocalWordLabels
      d * nativeJetFamilyMass (m := 1) (labels.degree 1) (T L) κ ρ R R (labels.directions 1)
        (fun p => VectorMeasure.dirac 0 (A L N p)) ≤ cap := by
  intro Side l win A T R hCut hPeriod
  have hR : 0 < R := half_pos (inv_pos.mpr (pow_pos zero_lt_two _))
  exact nativePositionMarkedContactMass_eventually_le_of_iteratedAmplitudes l atTop
    D g w (j+1) T κ ρ R hR (fun L => mul_pos hR
      (mul_pos (packet7InitialRadius_half_pos D) L.property)) A a cal d cap hd hcap hCut hPeriod

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
