-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.GaussianUVScalarAnalytic
public import TiltedIsing.Impl.RG.ReferenceDensityShells
import Mathlib.Tactic
/-! Gaussian UV input, Lemma 5.49 [`lem:gaussian-uv-input`], proof 10274–10433. -/
@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
noncomputable section
open Classical
abbrev RelV2 (k : ℕ) := Fin (k-1) → ℝ × ℝ
abbrev LabelsV2 (f : ℕ) := Fin f → ℤˣ × Bool
abbrev MeasuresV2 (k : ℕ) := VectorMeasure (RelV2 k) ℂ
abbrev FamilyV2 := ∀ f m : ℕ, LabelsV2 f → (Fin m → ℤˣ) → ℕ → ℝ → ℤ → ℕ → MeasuresV2 (f+m)
def posV2 {k : ℕ} (x : RelV2 k) (i : Fin k) : ℝ × ℝ :=
  if hi : i.val = 0 then 0 else x ⟨i.val-1, by have := i.isLt; omega⟩
def cellV2 (k : ℕ) (L : ℝ) : Set (RelV2 k) :=
  {x | ∀ i, x i ∈ Ico (-L/2) (L/2) ×ˢ Ico (-L/2) (L/2)}
/-- Shortest Euclidean torus distance in adapted units. Period zero selects the plane. -/
def weightV2 {k : ℕ} (D : AdaptedInfraredCutoffData) (c L : ℝ) (x : RelV2 k) : ℝ≥0∞ := by
  let w (y : ℝ) := y - L * (⌊y/L + 1/2⌋ : ℤ)
  let d (i j : Fin k) :=
    let z := posV2 x i - posV2 x j
    packet8UVLengthUnit D * planeNorm (w z.1, w z.2)
  let diam := (Finset.univ.sup fun i => Finset.univ.sup fun j => ENNReal.ofReal (d i j)).toReal
  let tree := sInf {v : ℝ | ∃ (p : Equiv.Perm (Fin k)) (parent : Fin k → Fin k),
    (∀ i : Fin k, i.val ≠ 0 → parent i < i) ∧
    v = ∑ i : Fin k, if i.val = 0 then 0 else Real.sqrt (d (p i) (p (parent i)))}
  exact ENNReal.ofReal ((1+diam)^2 * Real.exp (c*tree))
def tvV2 {k : ℕ} (D : AdaptedInfraredCutoffData) (c L : ℝ) (E : Set (RelV2 k))
    (μ : MeasuresV2 k) := ∫⁻ x in E, weightV2 D c L x ∂μ.variation
def taylorV2 {m : ℕ} (r : ℕ) (F : ℂ → (Fin m → ℂ) → ℂ) : ℂ :=
  ((r.factorial : ℂ)*(m.factorial : ℂ))⁻¹ *
    iteratedDeriv r (fun g => gmt20MixedDerivative (F g)) 0
def coordV2 {d : ℕ} (S : Finset (Fin (4*d))) (y : Alg d) : ℂ :=
  if S = ∅ then Complex.log (scalarPart y) else (basis d).repr (logNormalized y) S
/-- Unit Dirac covariance with the exact upper multiplier and clipped lower radius.
The carrier Q can contain any prescribed finite background. -/
def unitWeightV2 (D : AdaptedInfraredCutoffData) (L : ℝ) (N Q : ℤ) (h : ℕ)
    {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) (u : ℂ) (t : Fin m → ℂ) :=
  let P := packet7C3Parameters D
  let B := gmt20NativeUVRadius Q
  let c := min (packet7InitialRadius D * (2:ℝ)^h) (gmt20NativeUVRadius N)
  let H := fun i : Fin (irDim B L) =>
    let a := (irEquiv B L).symm i
    let k := adaptedMode L a.1.val
    (L:ℂ)^2 * ((packet7C3UVProfile.cutoff P L N a.1.val - P.irCutoff c 0 k : ℝ) : ℂ) /
      referenceDensityShellDispersion (decide (a.2 = 1)) k
  partialWick H (expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian u L Q +
    gmt20SignedUVSourceTerm P packet7C3UVProfile L Q J t)))
/-- Fourier projection of an ordered, factorial-normalized relative measure. -/
def projectionV2 {f m : ℕ} (L : ℝ) (q : Fin f → ℝ × ℝ) (p : Fin m → ℝ × ℝ)
    (μ : MeasuresV2 (f+m)) : ℂ :=
  let dot := fun (x : RelV2 (f+m)) (i : Fin (f+m)) =>
    let k : ℝ × ℝ := Fin.addCases (motive := fun (_ : Fin (f+m)) => ℝ × ℝ) q p i
    let z := posV2 x i
    k.1*z.1 + k.2*z.2
  let phase := fun x => Complex.exp (Complex.I * ((∑ i, dot x i : ℝ) : ℂ))
  if (∑ i, q i) + (∑ j, p j) = 0 then
    (f.factorial : ℂ) * (L:ℂ)^2 / (L:ℂ)^(2*f) *
      ((∫ᵛ x, (phase x).re ∂•μ) + Complex.I * (∫ᵛ x, (phase x).im ∂•μ))
  else 0
/-- Unit readout on enlarged carriers and physical readout on the carrier. -/
def dictionaryV2 (D : AdaptedInfraredCutoffData) (K : FamilyV2) (L : ℝ) (N : ℤ) : Prop :=
  ∀ (physical : Bool) (Q : ℤ), N ≤ Q → ∀ h : ℕ, (physical = true → h = 0 ∧ Q = N) →
  let P := packet7C3Parameters D
  let B := if physical then packet7InitialRadius D else gmt20NativeUVRadius Q
  ∀ (f m r : ℕ) (v : Fin f → IRPair B L × Bool) (ω : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ),
    let J := fun j => packet8UVPlaneWave L (ω j) (packet8UVTransfer D L (n j))
    let F := fun g t => if physical then
        gmt20NativeRestrictModes (packet7InitialRadius D) B L
          (gmt20SignedUVWeight P packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g J L N t)
      else gmt20NativeRestrictModes (gmt20NativeUVRadius Q) B L (unitWeightV2 D L N Q h J g t)
    let a := fun i => (irEquiv B L) (v i).1
    let S := Finset.univ.image fun i => phiIdx (a i) (v i).2
    let sign := (basis _).repr ((List.ofFn fun i => phi (v i).2 (a i)).prod) S
    let raw := fun g t => if physical && decide (f = 0 ∧ 0 < m) then packet8UVScalarN D g J L N t
                          else coordV2 S (F g t)
    let μ := K f m (fun i => ((v i).1.2,(v i).2)) ω r L N h
    let factor := if physical then packet8UVPhysicalOrderFactor D r m *
                    Real.rpow (packet8UVDiscriminant D) ((f:ℝ)/4) else 1
    AnalyticAt ℂ (fun z : ℂ × (Fin m → ℂ) => raw z.1 z.2) 0 ∧
    sign * taylorV2 r raw = if ∀ i, packet7C3UVProfile.cutoff P L Q (v i).1.1.val ≠ 0 then
      (factor : ℂ) * projectionV2 L
        (fun i => let k := adaptedMode L (v i).1.1.val; if (v i).2 then k else -k)
        (fun j => (2*Real.pi/L*(n j).1, 2*Real.pi/L*(n j).2)) μ else 0
def limitsV2 {k : ℕ} (D : AdaptedInfraredCutoffData) (c' : ℝ) (W : ℝ → ℤ → MeasuresV2 k) : Prop :=
  ∃ (T : ℝ → MeasuresV2 k) (P : MeasuresV2 k),
    (∀ L, 8 ≤ packet8UVTorusSize D L → Tendsto (fun N => tvV2 D c' L univ (W L N - T L)) atTop (𝓝 0)) ∧
    ∀ R : ℝ, 0 < R → Tendsto (fun L => tvV2 D c' 0 (Metric.ball 0 R) (T L - P)) atTop (𝓝 0)
def massV2 (D : AdaptedInfraredCutoffData) (K : FamilyV2) (c L : ℝ) (N : ℤ)
    (f m r : ℕ) (h : ℕ) (increment : Bool) : ℝ≥0∞ :=
  ∑ α : LabelsV2 f, ∑ ω : Fin m → ℤˣ,
    let W := K f m α ω r L N
    tvV2 D c L univ (if increment then W h - W (h+1) else W h)
/-- Finite-cutoff statement for every finite list of source directions. -/
def Packet8UVFiniteAnalyticV2 (D : AdaptedInfraredCutoffData) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ (N : ℤ) (m : ℕ) (J : Fin m → ℤˣ → ℝ × ℝ → ℂ),
    AnalyticAt ℂ (fun z : ℂ × (Fin m → ℂ) => packet8UVScalarN D z.1 J L N z.2) 0 ∧
    ∀ S, AnalyticAt ℂ (fun z : ℂ × (Fin m → ℂ) => (basis _).repr (logNormalized
      (gmt20SignedUVWeight (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian z.1 J L N z.2)) S) 0
structure Packet8GaussianUVAtV2 (D : AdaptedInfraredCutoffData) (a bu γu bg γg c c' C : ℝ) : Prop where
  bound_pos : 0 < C
  finiteGerms : Packet8UVFiniteAnalyticV2 D
  coupling : Packet8UVRadiusTransport D γg γu
  sources : 0 < bg ∧ 0 < bu ∧ bg ≤ Real.sqrt (packet8UVDiscriminant D) * bu
  quadratic : Packet8UVYBoundAt D c γg C ∧ Packet8UVYLimitsMeasuredAt D c c'
  vacuum : Packet8UVVacuumZeroFree D γg
  kernels : ∃ K : FamilyV2,
    (∀ f m α ω r, (2 ≤ f ∨ (f = 0 ∧ 3 ≤ m)) →
      limitsV2 D c' (fun L N => K f m α ω r L N 0)) ∧
    ∀ L, 8 ≤ packet8UVTorusSize D L → ∀ N, packet7InitialRadius D ≤ gmt20NativeUVRadius N →
      dictionaryV2 D K L N ∧
      (∀ f m α ω r h,
        let μ := K f m α ω r L N h
        μ.variation univ < ⊤ ∧ μ.variation (cellV2 (f+m) L)ᶜ = 0 ∧ (Odd f → μ = 0)) ∧
      (∀ α ω r, K 0 1 α ω r L N 0 = 0) ∧
      (let A := max a (a * Real.rpow (packet8UVDiscriminant D) (1/4))
       (∑' f : ℕ, ∑' m : ℕ, ∑' r : ℕ, ENNReal.ofReal A^(f+2) * ENNReal.ofReal bu^m *
         ENNReal.ofReal γu^r * massV2 D K c L N (f+2) m r 0 false) ≤ ENNReal.ofReal C) ∧
      (∀ m h : ℕ, (∑' r : ℕ, ENNReal.ofReal γu^r * massV2 D K c L N 0 m r h true) ≤
        ENNReal.ofReal (C * bu⁻¹^m * (2:ℝ)^(((h:ℤ)+1)*(2-(m:ℤ))))) ∧
      ∀ m : ℕ, 3 ≤ m → (∑' r : ℕ, ENNReal.ofReal γg^r *
        ENNReal.ofReal (packet8UVPhysicalOrderFactor D r m) * massV2 D K c L N 0 m r 0 false) ≤
        ENNReal.ofReal (C * bg⁻¹^m)
def Packet8GaussianUVInputV2 (D : AdaptedInfraredCutoffData) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ bu γu bg γg c c' C : ℝ, Packet8GaussianUVAtV2 D a bu γu bg γg c c' C
def Packet8GaussianUVInputOnCompactV2 {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (S : Set ι) (A : Set (Matrix (Fin 2) (Fin 2) ℝ)) (d δ : ℝ) : Prop :=
  IsCompact A → 0 < d → 0 < δ →
  (∀ i ∈ S, referenceLatticeOrientedMatrix (D i) ∈ A ∧ δ ≤ packet8UVDiscriminant (D i) ∧
    (D i).shell.dStar.val = d) → ∀ a : ℝ, 0 < a →
  ∃ bu γu bg γg c c' C : ℝ, 0 < bu ∧ 0 < γu ∧ 0 < bg ∧ 0 < γg ∧ 0 < c' ∧ c' < c ∧ 0 < C ∧
    ∀ i ∈ S, Packet8GaussianUVAtV2 (D i) a bu γu bg γg c c' C
theorem Packet8GaussianUVAtV2.toOriginal {D a bu γu bg γg c c' C}
    (H : Packet8GaussianUVAtV2 D a bu γu bg γg c c' C) : Packet8GaussianUVInput D :=
  Packet8GaussianUVInputMeasured.toOriginal ⟨packet8UVScalarJointAnalytic_finiteCutoff D,
    c, γg, C, lt_trans H.quadratic.2.1 H.quadratic.2.2.1, H.coupling.1, H.bound_pos, H.quadratic.1, c', H.quadratic.2⟩
theorem Packet8GaussianUVInputV2.toOriginal {D} (H : Packet8GaussianUVInputV2 D) : Packet8GaussianUVInput D := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := H 1 zero_lt_one
  exact h.toOriginal

end
end TiltedIsing.Impl.RG.Weak51
end
