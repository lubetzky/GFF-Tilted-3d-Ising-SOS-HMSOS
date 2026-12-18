-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSourceBlocksSlim
public import TiltedIsing.Impl.RG.FiniteWindowTestedJetCalculus
public import TiltedIsing.Impl.RG.FiniteWindowJointStopRate
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout
import Mathlib.Tactic

/-! # The induction on source subsets for the tested-shell bound 

For a window `w`, a coupling `g` and sources `J`, `U_j(t)` denotes the prepared input coordinates
`packet9PreparedShellCoordinates w g F j t` of stage `j ≤ N = jointStop w`, with
`F = packet9BareProfileFourier J (packet9InitialDensity w.D g)`. For `j < N` one has
`U_{j+1} = Φ_j ∘ U_j` with the prepared step `Φ_j = packet9PreparedStep w g j`, and the
comparison shell is `∑_p D^{|p|} R_j (U_j 0) (D^{|b|} U_j 0 ...)`
(`packet9_comparisonShell_eq_sourceBlocks`). For a stage-indexed family of seminorms
`ν j` on the coordinates (one seminorm for all stages cannot contract, because the
linearised step is the identity on the directions not integrated at that step), the `ν j`-mass of
the mixed jet of `U_j` in the source directions `a: Fin k → Fin m` is `packet9PreparedJetMass`.

* `packet9_preparedJetMass_succ_le` is the one-block step
 `U_I(j+1) ≤ θ U_I(j) + ∑_{|π| ≥ 2} c_{|π|} ∏_{B ∈ π} U_B(j)` from multilinear `ν`-bounds on the
 derivatives of `Φ_j` at the base point;
* `packet9_preparedJetMass_decay` is the induction on the number of marks, giving `U_I(j) ≤ C q^j`
 from `c_1 ≤ θ < q`;
* `packet9JointStopTestedShellBoundAt_of_stagedJetEstimatesIn` closes the tested-shell bound at rate
 `q` from the same bounds on the outer derivatives of the root `R_j`, in `ν j`.

The multilinear bounds `ν (j+1) (D^n Φ_j y) ≤ c n ∏ ν j (y i)` on `Φ_j` and the bounds
`‖D^n R_j y‖ ≤ r n ∏ ν j (y i)` on `R_j`, required on a set `T j` that contains the jets of `U_j`
(for the even, scalar-free set `T j = PreparedTame w` see `FiniteWindowTestedJetTame.lean`),
and the stage-`0` bound are the analytic inputs (`Packet9StagedJetEstimatesIn`). -/

@[expose] public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- The coordinate space of the prepared input of the window `w`. -/
abbrev PreparedCoords (w : Window) :=
  Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)) → ℂ

/-- One prepared step in coordinates: the Gaussian integration of the shell input at stage `j`,
followed by the scalar logarithm and, below the joint stop, the shell input of stage `j + 1`. -/
def packet9PreparedStep (w : Window) (g : ℝ) (j : ℕ) (a : PreparedCoords w) :
    PreparedCoords w :=
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let V := logNormalized
    (integrate (P.shellCovariance c w.L j (zAt w g j)) (packet9ShellOfCoordinates a))
  fun S => (basis _).coord S
    (if j + 1 < jointStop w then gmt20NativeShellInput P c w.L (zAt w g (j+1)) V else V)

/-- Below the joint stop, the prepared coordinates of stage `j + 1` are the prepared step of those
of stage `j`. -/
theorem packet9PreparedShellCoordinates_succ (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (j : ℕ) (hj : j < jointStop w) (t : Fin m → ℂ) :
    packet9PreparedShellCoordinates w g F (j+1) t =
      packet9PreparedStep w g j (packet9PreparedShellCoordinates w g F j t) := by
  funext S
  simp only [packet9PreparedStep]
  rw [preparedInput_regular w g F j t hj, ← w_succ_integrate]
  rfl

/-- The prepared step is analytic at the base point of stage `j`, under the slim regularity. -/
theorem packet9PreparedStep_analyticAt_slim (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (hj : j < jointStop w)
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) :
    AnalyticAt ℂ (packet9PreparedStep w g j)
      (packet9PreparedShellCoordinates w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j 0) := by
  classical
  let F := packet9BareProfileFourier J (packet9InitialDensity w.D g)
  let a₀ := packet9PreparedShellCoordinates w g F j 0
  let P := packet7C3Parameters w.D
  let c := packet7InitialRadius w.D
  let C := P.shellCovariance c w.L j (zAt w g j)
  have ha : Packet9FiniteWindowAlgCoordsAnalytic
      (packet9ShellOfCoordinates : PreparedCoords w → Alg (irDim c w.L)) a₀ := by
    intro S
    have he (a : PreparedCoords w) :
        (basis _).coord S (packet9ShellOfCoordinates a) = a S := by
      classical
      simp [packet9ShellOfCoordinates, Module.Basis.coord_apply]
    simp only [he]
    let proj : PreparedCoords w →L[ℂ] ℂ := ContinuousLinearMap.proj S
    exact proj.analyticAt a₀
  have hi : Packet9FiniteWindowAlgCoordsAnalytic
      (fun a : PreparedCoords w => integrate C (packet9ShellOfCoordinates a)) a₀ :=
    packet9PilotCoordsLinearMap (partialWick C)
      (packet9PilotCoordsExpTrunc (packet9PilotCoordsLinearMap substitute.toLinearMap ha))
  have hvac : scalarPart (integrate C (packet9ShellOfCoordinates a₀)) ≠ 0 := by
    change scalarPart (integrate (P.shellCovariance c w.L j (zAt w g j))
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0
    rw [preparedInput_regular w g F j 0 hj, ← w_succ_integrate]
    exact hreg.vacuum (j+1) hj
  have hlog := packet9PilotCoordsLogNormalized hi hvac
  have hY : Packet9FiniteWindowAlgCoordsAnalytic
      (fun a : PreparedCoords w =>
        if j + 1 < jointStop w then
          gmt20NativeShellInput P c w.L (zAt w g (j+1))
            (logNormalized (integrate C (packet9ShellOfCoordinates a)))
        else logNormalized (integrate C (packet9ShellOfCoordinates a))) a₀ := by
    by_cases hr : j + 1 < jointStop w
    · simp only [hr, if_true]
      let K := localQuadratic c w.L (fun _ => 0) (fun χ =>
        (zAt w g (j+1) * Complex.I * P.sqrtDisc,
          -zAt w g (j+1) * ((χ : ℤ) : ℂ) * P.sqrtDisc))
      have hsub := packet9PilotCoordsAdd hlog (packet9PilotCoordsConst (-K) a₀)
      have hinput := packet9PilotCoordsLinearMap (rescaleEven (1 + zAt w g (j+1))⁻¹) hsub
      simpa [gmt20NativeShellInput, K, P, c, map_sub, sub_eq_add_neg] using hinput
    · simpa only [hr, if_false] using hlog
  exact AnalyticAt.pi fun S => hY S

/-- The `ν j`-mass of the mixed jet of the prepared coordinates of stage `j` in the source
directions `a : Fin k → Fin m`, for the stage-indexed seminorms `ν`. -/
def packet9PreparedJetMass (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (ν : ℕ → Seminorm ℂ (PreparedCoords w)) (j : ℕ) {k : ℕ} (a : Fin k → Fin m) : ℝ :=
  ν j (iteratedFDeriv ℂ k (packet9PreparedShellCoordinates w g F j) 0
    (fun s => Pi.single (a s) 1))

/-- The set `T j` contains all the mixed jets of the prepared coordinates of stage `j ≤ N`. -/
def Packet9PreparedJetsIn (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (T : ℕ → Set (PreparedCoords w)) : Prop :=
  ∀ j ≤ jointStop w, ∀ n (v : Fin n → (Fin m → ℂ)),
    iteratedFDeriv ℂ n (packet9PreparedShellCoordinates w g F j) 0 v ∈ T j

/-- Multilinear stage-indexed bounds on the derivatives of the prepared step `j` at the base point
`U_j(0)`: `ν (j+1) (D^n Φ_j (U_j 0) y) ≤ c n ∏ ν j (y i)` for every `n ≥ 1` and every tuple `y` in
the set `T j`. -/
def Packet9PreparedStepBounds (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (T : ℕ → Set (PreparedCoords w)) (ν : ℕ → Seminorm ℂ (PreparedCoords w)) (c : ℕ → ℝ)
    (j : ℕ) : Prop :=
  ∀ n, 1 ≤ n → ∀ y : Fin n → PreparedCoords w, (∀ i, y i ∈ T j) →
    ν (j+1) (iteratedFDeriv ℂ n (packet9PreparedStep w g j)
      (packet9PreparedShellCoordinates w g F j 0) y) ≤ c n * ∏ i, ν j (y i)

/-- Multilinear bounds on the derivatives of the outer scalar logarithm `R_j` of stage `j` at the
base point `U_j(0)`, in the seminorm of the same stage: `‖D^n R_j (U_j 0) y‖ ≤ r n ∏ ν j (y i)` for
every `n ≥ 1` and every tuple `y` in the set `T j`.  This pins `ν j` from below to the tested
quantity. -/
def Packet9PreparedRootBounds (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (T : ℕ → Set (PreparedCoords w)) (ν : ℕ → Seminorm ℂ (PreparedCoords w)) (r : ℕ → ℝ)
    (j : ℕ) : Prop :=
  ∀ n, 1 ≤ n → ∀ y : Fin n → PreparedCoords w, (∀ i, y i ∈ T j) →
    ‖iteratedFDeriv ℂ n (packet9PreparedShellRoot w g j
      (packet9PreparedShellCoordinates w g F j 0))
      (packet9PreparedShellCoordinates w g F j 0) y‖ ≤ r n * ∏ i, ν j (y i)

/-- The one-block step of the induction on source subsets: for `j < N`,
`U_I(j+1) ≤ c 1 U_I(j) + ∑_{|π| ≥ 2} c |π| ∏_{B ∈ π} U_B(j)`, the left-hand side in the `ν (j+1)`-mass
and the right-hand side in the `ν j`-mass. -/
theorem packet9_preparedJetMass_succ_le (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (T : ℕ → Set (PreparedCoords w)) (ν : ℕ → Seminorm ℂ (PreparedCoords w)) (c : ℕ → ℝ) (j : ℕ)
    (hj : j < jointStop w)
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hT : Packet9PreparedJetsIn w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) T)
    (hstep : Packet9PreparedStepBounds w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) T ν c j)
    {k : ℕ} (hk : 0 < k) (a : Fin k → Fin m) :
    packet9PreparedJetMass w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
        ν (j+1) a ≤
      c 1 * packet9PreparedJetMass w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) ν j a +
      ∑ p ∈ (Finset.univ : Finset (OrderedFinpartition k)).filter (fun p => 2 ≤ p.length),
        c p.length * ∏ b, packet9PreparedJetMass w g
          (packet9BareProfileFourier J (packet9InitialDensity w.D g)) ν j (a ∘ p.emb b) := by
  have hU : ContDiffAt ℂ k (packet9PreparedShellCoordinates w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) 0 :=
    (packet9PreparedShellCoordinates_analyticAt_slim w g J j hj.le hreg).contDiffAt
  have hΦ := (packet9PreparedStep_analyticAt_slim w g J j hj hreg).contDiffAt (n := (k : WithTop ℕ∞))
  have hcomp : packet9PreparedShellCoordinates w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (j+1) =
      packet9PreparedStep w g j ∘ packet9PreparedShellCoordinates w g
        (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j :=
    funext fun t => packet9PreparedShellCoordinates_succ w g _ j hj t
  unfold packet9PreparedJetMass
  rw [hcomp]
  exact seminorm_iteratedFDeriv_comp_le_oneBlock hk hΦ hU (T j) (fun n v => hT j hj.le n v)
    (ν j) (ν (j+1)) c (fun n hn _ y hy => hstep n hn y hy) (fun s => Pi.single (a s) 1)


/-- The induction on the number of marks: from the one-block step and a stage-`0` bound, every
`ν j`-mass of a mixed jet of `U_j` decays like `q^j` for `j ≤ N`, with the constant `decayConst c θ q B s`
that depends on neither the window nor the sources. -/
theorem packet9_preparedJetMass_decay (w : Window) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (T : ℕ → Set (PreparedCoords w)) (ν : ℕ → Seminorm ℂ (PreparedCoords w)) {c : ℕ → ℝ}
    {q θ : ℝ} (B : ℕ → ℝ) (hq1 : q < 1)
    (hθ0 : 0 ≤ θ) (hθq : θ < q) (hc1 : c 1 ≤ θ) (hc : ∀ n, 0 ≤ c n)
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hT : Packet9PreparedJetsIn w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) T)
    (hstep : ∀ j < jointStop w, Packet9PreparedStepBounds w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) T ν c j)
    (hbase : ∀ k, 0 < k → ∀ a : Fin k → Fin m, packet9PreparedJetMass w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) ν 0 a ≤ B k) :
    ∀ k, ∀ s, 0 < s → s ≤ k → ∀ a : Fin s → Fin m, ∀ j ≤ jointStop w,
      packet9PreparedJetMass w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
        ν j a ≤ decayConst c θ q B k * q ^ j :=
  geometric_decay_of_recursion (jointStop w) hq1 hθ0 hθq hc1 hc B
    (fun j _ a => packet9PreparedJetMass w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) ν j a)
    (fun j _ _ => apply_nonneg (ν j) _)
    (fun _ hk j hj a => packet9_preparedJetMass_succ_le w g J T ν c j hj hreg hT (hstep j hj) hk a)
    hbase

/-- The comparison shell at the joint stop from the decay of the masses and the multilinear bounds
on the outer scalar logarithm: `‖s_j‖ ≤ (∑_p r_{|p|} C^{|p|}) q^j`. -/
theorem packet9_comparisonShell_le_of_decay (w : Window) (g : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (T : ℕ → Set (PreparedCoords w)) (ν : ℕ → Seminorm ℂ (PreparedCoords w)) {r : ℕ → ℝ}
    {q Cd : ℝ} (hr : ∀ n, 0 ≤ r n) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hCd : 0 ≤ Cd)
    (hreg : Packet9TelescopeRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w))
    (hT : Packet9PreparedJetsIn w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) T)
    (j : ℕ) (hj : j ≤ jointStop w)
    (hroot : Packet9PreparedRootBounds w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) T ν r j)
    (hdec : ∀ s, 0 < s → s ≤ m → ∀ a : Fin s → Fin m, packet9PreparedJetMass w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) ν j a ≤ Cd * q ^ j) :
    ‖comparisonShell w g (packet9BareProfileFourier J (packet9InitialDensity w.D g))
        (jointStop w) j‖ ≤
      (∑ p : OrderedFinpartition m, r p.length * Cd ^ p.length) * q ^ j := by
  classical
  rw [packet9_comparisonShell_eq_sourceBlocks w g J j hj hreg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (hroot p.length (p.length_pos hm) _ fun b => hT j hj _ _).trans ?_
  have hbd : ∏ b, ν j (iteratedFDeriv ℂ (p.partSize b) (packet9PreparedShellCoordinates w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) j) 0
      (fun i => Pi.single (p.emb b i) 1)) ≤ ∏ b : Fin p.length, (Cd * q ^ j) :=
    Finset.prod_le_prod₀ (fun b _ => apply_nonneg (ν j) _) fun b _ =>
      hdec (p.partSize b) (p.partSize_pos b) (p.partSize_le b) (p.emb b)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul] at hbd
  have hq : q ^ (j * p.length) ≤ q ^ j :=
    pow_le_pow_of_le_one hq0 hq1 (Nat.le_mul_of_pos_right j (p.length_pos hm))
  calc r p.length * ∏ b, ν j _ ≤ r p.length * (Cd ^ p.length * q ^ (j * p.length)) :=
        mul_le_mul_of_nonneg_left hbd (hr _)
    _ ≤ r p.length * (Cd ^ p.length * q ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (pow_nonneg hCd _)) (hr _)
    _ = _ := by ring

/-- The analytic inputs of the tested-shell bound at rate `q` (stage-indexed
seminorms): a rate `θ < q`, coefficient sequences `c`, `r` with `c 1 ≤ θ`, stage-`0` bounds `B`,
and for each window `w` a set family `T w j` and seminorms `ν w j` on the prepared coordinates such
that, eventually in `L`, for every `h: 0 < L`, eventually in `M`, the sets `T w j` contain the jets
of `U_j` (`j ≤ N`), the prepared steps `j < N` satisfy `Packet9PreparedStepBounds`
(`ν w (j+1) (D^n Φ_j y) ≤ c n ∏ ν w j (y i)`), the roots `j ≤ N` satisfy
`Packet9PreparedRootBounds` (in `ν w j`), and the stage-`0` jets are `ν w 0`-bounded by `B`. -/
def Packet9StagedJetEstimatesIn (q : ℝ) (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∃ (θ : ℝ) (c r B : ℕ → ℝ) (T : ∀ w : Window, ℕ → Set (PreparedCoords w))
    (ν : ∀ w : Window, ℕ → Seminorm ℂ (PreparedCoords w)),
    0 ≤ θ ∧ θ < q ∧ c 1 ≤ θ ∧ (∀ n, 0 ≤ c n) ∧ (∀ n, 0 ≤ r n) ∧
    ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
      Packet9PreparedJetsIn ⟨D,L,h,M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u))
        (T ⟨D,L,h,M⟩) ∧
      (∀ j < jointStop ⟨D,L,h,M⟩, Packet9PreparedStepBounds ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) (T ⟨D,L,h,M⟩)
        (ν ⟨D,L,h,M⟩) c j) ∧
      (∀ j ≤ jointStop ⟨D,L,h,M⟩, Packet9PreparedRootBounds ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) (T ⟨D,L,h,M⟩)
        (ν ⟨D,L,h,M⟩) r j) ∧
      (∀ k, 0 < k → ∀ a : Fin k → Fin m, packet9PreparedJetMass ⟨D,L,h,M⟩ u
        (packet9BareProfileFourier J (packet9InitialDensity D u)) (ν ⟨D,L,h,M⟩) 0 a ≤ B k)

/-- The joint-stop tested-shell bound at rate `q < 1` from the guards, the vacua and the analytic
inputs `Packet9StagedJetEstimatesIn` (the induction on source subsets). -/
theorem packet9JointStopTestedShellBoundAt_of_stagedJetEstimatesIn {q : ℝ} (hq1 : q < 1)
    (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hGuard : Packet9JointStopGuards D u J) (hVac : Packet9JointStopVacua D u J)
    (hTerm : Packet9JointStopTerminalVacuum D u J) (hJet : Packet9StagedJetEstimatesIn q D u J) :
    Packet9JointStopTestedShellBoundAt q D u J := by
  obtain ⟨θ, c, r, B, T, ν, hθ0, hθq, hc1, hc, hr, hev⟩ := hJet
  have hq0 : 0 ≤ q := hθ0.trans hθq.le
  refine ⟨∑ p : OrderedFinpartition m, r p.length * decayConst c θ q B m ^ p.length,
    Finset.sum_nonneg fun p _ => mul_nonneg (hr _) (pow_nonneg (decayConst_nonneg _ _ _ _ _) _),
    ?_⟩
  filter_upwards [hGuard, hVac, hTerm, hev] with L hg hv ht he h
  filter_upwards [hg h, hv h, ht h, he h] with M g v t hM
  obtain ⟨hT, hstep, hroot, hbase⟩ := hM
  have hreg : Packet9TelescopeRegularity ⟨D,L,h,M⟩ u
      (packet9BareProfileFourier J (packet9InitialDensity D u)) (jointStop ⟨D,L,h,M⟩) :=
    ⟨v, g.1, g.2, t⟩
  have hdec := packet9_preparedJetMass_decay ⟨D,L,h,M⟩ u J (T ⟨D,L,h,M⟩) (ν ⟨D,L,h,M⟩) B hq1 hθ0
    hθq hc1 hc hreg hT hstep hbase m
  intro j hj
  exact packet9_comparisonShell_le_of_decay ⟨D,L,h,M⟩ u hm J (T ⟨D,L,h,M⟩) (ν ⟨D,L,h,M⟩) hr hq0
    hq1.le (decayConst_nonneg _ _ _ _ _) hreg hT j hj (hroot j hj)
    fun s hs hsm a => hdec s hs hsm a j hj

/-- The joint-stop hypothesis at rate `q < 1` from the guards, the two vacua and the analytic
inputs of the induction on source subsets: the consumer shape of
`packet9MatchedNativeCancellationDFIdentity_of_ward_and_jointStopAt_eventual`. -/
theorem packet9JointStopBoundAt_of_stagedJetEstimatesIn {q : ℝ} (hq1 : q < 1)
    (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hGuard : Packet9JointStopGuards D u J) (hVac : Packet9JointStopVacua D u J)
    (hTerm : Packet9JointStopTerminalVacuum D u J) (hJet : Packet9StagedJetEstimatesIn q D u J) :
    Packet9JointStopBoundAt q D u J :=
  packet9JointStopBoundAt_of_estimates D u J hGuard hVac hTerm
    (packet9JointStopTestedShellBoundAt_of_stagedJetEstimatesIn hq1 D u hm J hGuard hVac hTerm
      hJet)

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
