module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

/-!
# Equivariant Demushkin Bases and Non-Finite Generation of Kummer-Cyclotomic Kernels

Refutation of MathOverflow 512667 and classification of equivariant Demushkin bases.
-/

@[expose] public section

namespace Mathoverflow512667

/-- Uniformizer of a finite extension `K / ℚ_[p]`: an irreducible element of `𝒪_K`. -/
def IsUniformizer (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    (ϖ : K) : Prop :=
  ∃ x : integralClosure (PadicInt.subring p) K, (x : K) = ϖ ∧ Irreducible x

/-- The cardinality `|μ_{p^∞}(K)|` of the `p`-power roots of unity in `K`. -/
noncomputable def pPowerRootsCard (p : ℕ) (K : Type*) [Field K] : ℕ :=
  Nat.card {ζ : K | ∃ n : ℕ, ζ ^ (p ^ n) = 1}

/-- The maximal Galois pro-`p` extension `K(p)` of `K` inside `AlgebraicClosure K`. -/
noncomputable def maxProPExt (p : ℕ) (K : Type*) [Field K] :
    IntermediateField K (AlgebraicClosure K) :=
  sSup {L : IntermediateField K (AlgebraicClosure K) |
    FiniteDimensional K L ∧ Normal K L ∧ IsPGroup p (L ≃ₐ[K] L)}

/-- The Kummer-cyclotomic subextension `K(ζ_{p^∞}, ϖ^{1/p^∞})` inside `AlgebraicClosure K`. -/
noncomputable def kummerExt (p : ℕ) (K : Type*) [Field K] (ϖ : K) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K {α : AlgebraicClosure K |
    ∃ n : ℕ, α ^ (p ^ n) = 1 ∨ α ^ (p ^ n) = algebraMap K (AlgebraicClosure K) ϖ}

/-- The closed normal kernel `Gal(K(p) / K(ζ_{p^∞}, ϖ^{1/p^∞}))` inside `Gal(K(p)/K)`. -/
noncomputable def kummerKer (p : ℕ) (K : Type*) [Field K] (ϖ : K) :
    Set (maxProPExt p K ≃ₐ[K] maxProPExt p K) :=
  {σ | ∀ α : maxProPExt p K, (α : AlgebraicClosure K) ∈ kummerExt p K ϖ → σ α = α}

/-- The group commutator `[a, b] = a⁻¹ * b⁻¹ * a * b`. -/
def groupComm {H : Type*} [Group H] (a b : H) : H :=
  a⁻¹ * b⁻¹ * a * b

/-- The ordered commutator product `[x 0, x 1] * ⋯ * [x (2m - 2), x (2m - 1)]`. -/
def commPairProd {H : Type*} [Group H] : ℕ → (ℕ → H) → H
  | 0, _ => 1
  | m + 1, x => commPairProd m x * groupComm (x (2 * m)) (x (2 * m + 1))

/-- The Demushkin relator `x₀^q [x₀, x₁] ⋯ [x_d, x_{d+1}]` on `d + 2` generators. -/
def demushkinRelator {H : Type*} [Group H] (q d : ℕ) (x : Fin (d + 2) → H) : H :=
  (x 0) ^ q * commPairProd (d / 2 + 1) (fun i => if h : i < d + 2 then x ⟨i, h⟩ else 1)

/-- The subgroup `(Kˣ)^p` of `p`-th powers in `Kˣ`. -/
def kthPowerSubgroup (p : ℕ) (K : Type*) [Field K] : Subgroup Kˣ :=
  (powMonoidHom p : Kˣ →* Kˣ).range

/-- Whether `N ⊆ G` is the closure of the normal closure of at most `r` elements. -/
def IsClosedNormalGenByLe (G : Type*) [Group G] [TopologicalSpace G] (N : Set G) (r : ℕ) : Prop :=
  ∃ y : Fin r → G, closure ((Subgroup.normalClosure (Set.range y) : Subgroup G) : Set G) = N

/-- Whether `N ⊆ G` is the closure of a finitely generated subgroup of `G`. -/
def IsTopologicallyFGSet (G : Type*) [Group G] [TopologicalSpace G] (N : Set G) : Prop :=
  ∃ (r : ℕ) (y : Fin r → G), closure ((Subgroup.closure (Set.range y) : Subgroup G) : Set G) = N

/-- Existence of an equivariant Demushkin generating tuple of `G_K(p)` matching `kummerKer`. -/
def HasEquivariantDemushkinBasis (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    (ϖ : K) : Prop :=
  let d := Module.finrank ℚ_[p] K
  let q := pPowerRootsCard p K
  let G := (maxProPExt p K ≃ₐ[K] maxProPExt p K)
  ∃ x : Fin (d + 2) → G, (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
    demushkinRelator q d x = 1 ∧
    ((Subgroup.normalClosure
      (Set.range (fun i : Fin d => x i.succ.succ))).topologicalClosure : Set G) =
        kummerKer p K ϖ

section LocalFieldDVR

variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K]

open Polynomial Finset Subgroup Multiplicative IntermediateField Ideal.Quotient Module Ideal
omit [FiniteDimensional ℚ_[p] K] in
private lemma s1_OE : ∃ S : Subring K, S = (integralClosure (PadicInt.subring p) K).toSubring :=
  ⟨_, rfl⟩
omit [FiniteDimensional ℚ_[p] K] in
private noncomputable def s1_O : Subring K := (s1_OE p K).choose
omit [FiniteDimensional ℚ_[p] K] in
private lemma s1_Om {x : K} : x ∈ s1_O p K ↔ IsIntegral (PadicInt.subring p) x := by
  rw [s1_O, (s1_OE p K).choose_spec]; rfl
omit [FiniteDimensional ℚ_[p] K] in
private noncomputable def x15 : s1_O p K ≃+* integralClosure (PadicInt.subring p) K where
  toFun x := ⟨x.1, (s1_Om p K).mp x.2⟩; invFun x := ⟨x.1, (s1_Om p K).mpr x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
omit [FiniteDimensional ℚ_[p] K] in
private lemma q12E : ∃ f : K → ℤ, ∀ x, f x = (by
    classical exact if x = 0 then 0 else (Algebra.norm ℚ_[p] x).valuation) := ⟨_, fun _ => rfl⟩
omit [FiniteDimensional ℚ_[p] K] in
private noncomputable def q12 : K → ℤ := (q12E p K).choose
omit [FiniteDimensional ℚ_[p] K] in
private lemma q12s (x : K) : q12 p K x = (by
    classical exact if x = 0 then 0 else (Algebra.norm ℚ_[p] x).valuation) :=
  (q12E p K).choose_spec x
private lemma x2f {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    q12 p K (x * y) = q12 p K x + q12 p K y := by
  simp only [q12s, hx, hy, mul_ne_zero hx hy, ↓reduceIte, map_mul]
  exact Padic.valuation_mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy)
private lemma w18 {a : ℚ_[p]} (ha : a ≠ 0) :
    q12 p K (algebraMap ℚ_[p] K a) = (Module.finrank ℚ_[p] K : ℤ) * a.valuation := by
  simp [q12s, show algebraMap ℚ_[p] K a ≠ 0 by simpa using ha,
    Algebra.norm_algebraMap, Padic.valuation_pow]
private lemma x23 : q12 p K (p : K) = finrank ℚ_[p] K := by
  simpa [Padic.valuation_p] using w18 p K (a := p) (by exact_mod_cast hp.out.ne_zero)
omit [FiniteDimensional ℚ_[p] K] in
private lemma w0e : (p : K) ≠ 0 :=
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  Nat.cast_ne_zero.mpr hp.out.ne_zero
private lemma w07 {z : K} (hz : z ≠ 0) :
    spectralNorm ℚ_[p] K z ^ finrank ℚ_[p] K = (p : ℝ) ^ (-q12 p K z) := by
  let F := adjoin ℚ_[p] ({z} : Set K); let w : F := ⟨z, mem_adjoin_simple_self ℚ_[p] z⟩
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z
  have hpg := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi)
  rw [adjoin.powerBasis_dim hi, adjoin.powerBasis_gen hi] at hpg
  have h0 : ‖Algebra.norm ℚ_[p] w‖ = ‖(minpoly ℚ_[p] z).coeff 0‖ := by
    change Algebra.norm ℚ_[p] w = (-1) ^ _ * (minpoly ℚ_[p] w).coeff 0 at hpg
    rw [← minpoly.algHom_eq F.val F.val.injective w] at hpg; simpa using congrArg norm hpg
  have := Module.Free.of_divisionRing ℚ_[p] F; have := Module.Free.of_divisionRing F K
  rw [← finrank_mul_finrank ℚ_[p] F K, pow_mul, adjoin.finrank hi,
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := K) z,
    ← Real.rpow_natCast _ (minpoly ℚ_[p] z).natDegree, ← Real.rpow_mul (norm_nonneg _),
    one_div_mul_cancel (by exact_mod_cast (minpoly.natDegree_pos hi).ne'), Real.rpow_one, ← h0,
    ← norm_pow, ← map_pow, show w ^ finrank F K = Algebra.norm F (algebraMap F K w) from
      (Algebra.norm_algebraMap w).symm, Algebra.norm_norm, show algebraMap F K w = z from rfl,
    Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.mpr hz)]
  simp only [zpow_neg, q12s, hz, ↓reduceIte]
private lemma w11 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    spectralNorm ℚ_[p] K x ≤ spectralNorm ℚ_[p] K y ↔ q12 p K y ≤ q12 p K x := by
  rw [← pow_le_pow_iff_left₀ (spectralNorm_nonneg x) (spectralNorm_nonneg y)
    (finrank_pos (R := ℚ_[p]) (M := K)).ne', w07 p K hx, w07 p K hy,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt), neg_le_neg_iff]
private lemma q0f : ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ q12 p K x = n :=
  ⟨finrank ℚ_[p] K, finrank_pos, p, w0e p K, x23 p K⟩
private noncomputable def s1_f : ℕ := by classical exact Nat.find (q0f p K)
private lemma x67 :
    0 < s1_f p K ∧ ∃ x : K, x ≠ 0 ∧ q12 p K x = (s1_f p K : ℤ) := by
  classical exact Nat.find_spec (q0f p K)
private lemma x1c {x : K} (hx : x ≠ 0) (k : ℤ) :
    q12 p K (x ^ k) = k * q12 p K x := by
  simp only [q12s, hx, zpow_ne_zero k hx, ↓reduceIte, Algebra.norm_zpow,
    Padic.valuation_zpow]
private lemma s1_fDvd (x : K) : (s1_f p K : ℤ) ∣ q12 p K x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx; · simp only [q12s, ↓reduceIte, dvd_zero]
  obtain ⟨hf, π, hπ0, hπv⟩ := x67 p K
  set f := (s1_f p K : ℤ); have hf0 : 0 < f := Nat.cast_pos.mpr hf
  have hr0 := Int.emod_nonneg (q12 p K x) hf0.ne'
  refine Int.dvd_of_emod_eq_zero (by_contra fun hr => ?_)
  have : s1_f p K ≤ (q12 p K x % f).toNat := Nat.find_min' (q0f p K)
    ⟨by omega, _, mul_ne_zero hx (zpow_ne_zero _ hπ0), by
      rw [Int.toNat_of_nonneg hr0, x2f p K hx (zpow_ne_zero _ hπ0),
        x1c p K hπ0 (-(q12 p K x / f)), hπv]
      linarith [Int.mul_ediv_add_emod (q12 p K x) f]⟩
  linarith [Int.emod_lt_of_pos (q12 p K x) hf0, Int.toNat_of_nonneg hr0]
private lemma q00E : ∃ f : K → ℤ, ∀ x, f x = q12 p K x / (s1_f p K : ℤ) := ⟨_, fun _ => rfl⟩
private noncomputable def q00 : K → ℤ := (q00E p K).choose
private lemma q00s (x : K) : q00 p K x = q12 p K x / (s1_f p K : ℤ) := (q00E p K).choose_spec x
private lemma w00 (x : K) :
    q12 p K x = (s1_f p K : ℤ) * q00 p K x := by
  rw [q00s]; exact (Int.mul_ediv_cancel' (s1_fDvd p K x)).symm
private lemma w1a : (0 : ℤ) < s1_f p K := by exact_mod_cast (x67 p K).1
private lemma w08 {x : K} (hx : x ≠ 0) (k : ℤ) :
    q00 p K (x ^ k) = k * q00 p K x := by
  simp only [q00s, x1c p K hx]
  exact Int.mul_ediv_assoc k (s1_fDvd p K x)
private lemma nV_m {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    q00 p K (x * y) = q00 p K x + q00 p K y :=
  mul_left_cancel₀ (w1a p K).ne' <| by
    simp only [mul_add, ← w00, x2f p K hx hy]
private lemma nV_1 : q00 p K 1 = 0 := by
  simp [q00s, q12s]
private lemma q1a {x : K} (hx : x ≠ 0) : q00 p K x⁻¹ = -q00 p K x := by
  simpa using w08 p K hx (-1)
private lemma nV_pw {x : K} (hx : x ≠ 0) (n : ℕ) :
    q00 p K (x ^ n) = (n : ℤ) * q00 p K x := by simpa only [zpow_natCast] using w08 p K hx n
private lemma x5e (x : K) : q00 p K (-x) = q00 p K x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp only [neg_zero]
  have h1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have := nV_pw p K h1 2; rw [neg_one_sq, nV_1] at this
  rw [← neg_one_mul, nV_m p K h1 hx]; omega
private lemma x39 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (q00 p K x) (q00 p K y) ≤ q00 p K (x + y) := by
  have hf := w1a p K; have hna := isNonarchimedean_spectralNorm (K := ℚ_[p]) x y
  have hr : min (q12 p K x) (q12 p K y) ≤ q12 p K (x + y) :=
    (le_total (spectralNorm ℚ_[p] K x) (spectralNorm ℚ_[p] K y)).elim
      (fun h => (min_le_right _ _).trans ((w11 p K hxy hy).mp (max_eq_right h ▸ hna)))
      (fun h => (min_le_left _ _).trans ((w11 p K hxy hx).mp (max_eq_left h ▸ hna)))
  rwa [w00, w00, w00,
    ← mul_min_of_nonneg _ _ hf.le, mul_le_mul_iff_right₀ hf] at hr
private lemma q28 (x : K) :
    x ∈ s1_O p K ↔ x = 0 ∨ 0 ≤ q00 p K x := by
  let R := PadicInt.subring p
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed ℤ_[p])
  have : IsFractionRing R ℚ_[p] := inferInstanceAs (IsFractionRing ℤ_[p] ℚ_[p])
  have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  refine Iff.trans ?_ (show spectralNorm ℚ_[p] K x ≤ 1 ↔ _ by
    rcases eq_or_ne x 0 with rfl | hx; · simp only [spectralNorm_zero, zero_le_one, true_or]
    simp [← spectralNorm_one (K := ℚ_[p]) (L := K), w11 p K hx one_ne_zero, hx,
      w00, nV_1, mul_nonneg_iff_of_pos_left (w1a p K)])
  rw [s1_Om, spectralNorm, spectralValue_le_one_iff hmon]
  refine ⟨fun hx n => by rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hx, coeff_map]
                         exact ((minpoly R x).coeff n).2, fun hc => ?_⟩
  obtain ⟨q, hm, _, hqm⟩ := lifts_and_degree_eq_and_monic (f := algebraMap R ℚ_[p])
    ((lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩) hmon
  exact ⟨q, hqm, by rw [show eval₂ _ x q = aeval x (q.map (algebraMap R ℚ_[p])) by
    rw [aeval_def, eval₂_map]; rfl, hm]; exact minpoly.aeval ℚ_[p] x⟩
private lemma pr_14 {x : s1_O p K} (hx : (x : K) ≠ 0) :
    0 ≤ q00 p K (x : K) := ((q28 p K _).mp x.2).resolve_left hx
private lemma x08 (x : s1_O p K) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ q00 p K (x : K) = 0 := by
  let O := s1_O p K
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨h0, hv⟩ => .of_mul_eq_one ⟨(x : K)⁻¹, (q28
    p K _).mpr (.inr (by
        simp only [q1a p K h0, hv, neg_zero, Std.le_refl]))⟩ (Subtype.ext (mul_inv_cancel₀ h0))⟩
  subst hu; have hm : ((u : O) : K) * (↑u⁻¹ : O) = 1 := congrArg Subtype.val u.mul_inv
  have h1 := left_ne_zero_of_mul_eq_one hm; have h2 := right_ne_zero_of_mul_eq_one hm
  have := (nV_m p K h1 h2).symm.trans (hm.symm ▸ nV_1 p K)
  exact ⟨h1, by linarith [pr_14 p K h1, pr_14 p K h2]⟩
private lemma x5a {x : K} (hx : x ≠ 0) (hv : q00 p K x = 0) :
    ∃ u : (s1_O p K)ˣ, ((u : s1_O p K) : K) = x :=
  let ⟨u, hu⟩ := (x08 p K
    ⟨x, (q28 p K x).mpr (.inr hv.ge)⟩).mpr ⟨hx, hv⟩
  ⟨u, congrArg Subtype.val hu⟩
private lemma q18E : ∃ e : ℕ, e = (q00 p K (p : K)).toNat := ⟨_, rfl⟩
private noncomputable def q18 : ℕ := (q18E p K).choose
private lemma x1e :
    q18 p K * s1_f p K = Module.finrank ℚ_[p] K := by
  have h := (x23 p K).symm.trans (w00 p K p)
  have := w1a p K; have : (0 : ℤ) < finrank ℚ_[p] K := by exact_mod_cast finrank_pos
  exact_mod_cast (show (q18 p K : ℤ) * s1_f p K = finrank ℚ_[p] K by
    rw [q18, (q18E p K).choose_spec, Int.toNat_of_nonneg (by nlinarith), mul_comm, ← h])
private lemma x4f : q00 p K (p : K) = (q18 p K : ℤ) :=
  mul_left_cancel₀ (w1a p K).ne' <| by
    rw [← w00, x23, ← x1e]; push_cast; ring
private lemma w13 :
    ∃ π : s1_O p K, (π : K) ≠ 0 ∧ q00 p K (π : K) = 1 := by
  obtain ⟨_, x, hx0, hxv⟩ := x67 p K
  have hv : q00 p K x = 1 := by rw [q00s, hxv, Int.ediv_self (w1a p K).ne']
  exact ⟨⟨x, (q28 p K x).mpr (.inr (by omega))⟩, hx0, hv⟩
private lemma q14 (ϖ : K) :
    IsUniformizer p K ϖ ↔ ϖ ≠ 0 ∧ q00 p K ϖ = 1 := by
  have hu := x08 p K; have hmI := q28 p K; let e := x15 p K
  refine ⟨fun ⟨x', hx, hi'⟩ => hx ▸ ?_, fun ⟨h0, h1⟩ => ?_⟩
  · let x : s1_O p K := e.symm x'
    have hi : Irreducible x := (MulEquiv.irreducible_iff e.toMulEquiv).mp hi'
    have hx0 : (x : K) ≠ 0 := fun h => hi.ne_zero (Subtype.ext h)
    have hge : 0 ≤ q00 p K (x : K) := pr_14 p K hx0
    have hne : q00 p K (x : K) ≠ 0 := fun h => hi.not_isUnit ((hu x).mpr ⟨hx0, h⟩)
    refine ⟨hx0, by_contra fun h1 => ?_⟩; obtain ⟨π, hπ0, hπ1⟩ := w13 p K
    have hv : q00 p K ((x : K) * (π : K)⁻¹) = q00 p K (x : K) - 1 := by
      rw [nV_m p K hx0 (inv_ne_zero hπ0), q1a p K hπ0, hπ1]; ring
    rcases hi.isUnit_or_isUnit (a := ⟨_, (hmI _).mpr (.inr (by omega))⟩) (b := π)
        (Subtype.ext (inv_mul_cancel_right₀ hπ0 (x : K)).symm) with h | h
    · exact absurd ((hu _).mp h).2 (by
        change q00 p K ((x : K) * _) ≠ 0; rw [hv]; exact sub_ne_zero.mpr h1)
    · linarith [((hu π).mp h).2]
  · refine ⟨e ⟨ϖ, (hmI ϖ).mpr (.inr (by omega))⟩, rfl, (MulEquiv.irreducible_iff e.toMulEquiv).mpr
      ⟨fun h => by linarith [((hu _).mp h).2], fun a b he => ?_⟩⟩
    have hm : (a : K) * b = ϖ := (congrArg Subtype.val he).symm
    have ha := left_ne_zero_of_mul (hm.symm ▸ h0); have hb := right_ne_zero_of_mul (hm.symm ▸ h0)
    have := (nV_m p K ha hb).symm.trans (hm.symm ▸ h1)
    have := pr_14 p K ha; have := pr_14 p K hb
    exact (eq_or_ne (q00 p K a) 0).elim (fun h => .inl ((hu a).mpr ⟨ha, h⟩))
      (fun _ => .inr ((hu b).mpr ⟨hb, by omega⟩))
private noncomputable def s1_I (k : ℕ) : Ideal (s1_O p K) where
  carrier := {x | (x : K) = 0 ∨ (k : ℤ) ≤ q00 p K (x : K)}
  zero_mem' := .inl rfl
  add_mem' {a b} ha hb := or_iff_not_imp_left.mpr fun hab => by
    change (k : ℤ) ≤ q00 p K ((a : K) + b)
    rcases eq_or_ne (a : K) 0 with h | h; · simpa [h] using hb.resolve_left (by simpa [h] using hab)
    rcases eq_or_ne (b : K) 0 with h' | h'; · simpa only [h', add_zero] using ha.resolve_left h
    exact (le_min (ha.resolve_left h) (hb.resolve_left h')).trans (x39 p K h h' hab)
  smul_mem' c {x} hx := or_iff_not_imp_left.mpr fun hcx => by
    have hc := left_ne_zero_of_mul hcx; have hx0 := right_ne_zero_of_mul hcx
    change (k : ℤ) ≤ q00 p K ((c : K) * x)
    linarith [nV_m p K hc hx0, pr_14 p K hc, hx.resolve_left hx0]
private lemma w01 {a b : ℕ} (h : a ≤ b) : s1_I p K b ≤ s1_I p K a :=
  fun _ hx => hx.imp_right (le_trans (by exact_mod_cast h))
private lemma x51 {m k : ℕ} (x : s1_O p K) {y : s1_O p K}
    (hy0 : (y : K) ≠ 0) (hyv : q00 p K (y : K) = m) :
    x * y ∈ s1_I p K (m + k) ↔ x ∈ s1_I p K k := by
  rcases eq_or_ne (x : K) 0 with hx | hx
  · exact ⟨fun _ => .inl hx, fun _ => .inl (by change (x : K) * y = 0; simp only [hx, zero_mul])⟩
  change (x : K) * y = 0 ∨ _ ≤ q00 p K ((x : K) * y) ↔ (x : K) = 0 ∨ _
  simp only [hx, mul_ne_zero hx hy0, false_or, nV_m p K hx hy0, hyv, Nat.cast_add]; omega
private lemma xa3 {m : ℕ} (x : s1_O p K) {y : s1_O p K}
    (hy0 : (y : K) ≠ 0) (hyv : q00 p K (y : K) = m) : x * y ∈ s1_I p K m :=
  (x51 p K (k := 0) x hy0 hyv).mpr ((q28 p K x.1).mp x.2)
private lemma x90 {m k : ℕ} {x y : s1_O p K} (hy0 : (y : K) ≠ 0)
    (hyv : q00 p K (y : K) = m) (hx : x ∈ s1_I p K (m + k)) :
    ∃ z ∈ s1_I p K k, z * y = x := by
  have hm : (x : K) * (y : K)⁻¹ = 0 ∨ (k : ℤ) ≤ q00 p K ((x : K) * (y : K)⁻¹) :=
    or_iff_not_imp_left.mpr fun h => by
      have hx0 := left_ne_zero_of_mul h; have := hx.resolve_left hx0
      rw [nV_m p K hx0 (inv_ne_zero hy0), q1a p K hy0, hyv]; push_cast at this; omega
  exact ⟨⟨_, (q28 p K _).mpr (hm.imp_right (le_trans (by positivity)))⟩, hm,
    Subtype.ext (inv_mul_cancel_right₀ hy0 (x : K))⟩
private lemma xa2 (m : ℕ) :
    let Im := (s1_I p K m).toAddSubgroup
    Nat.card (Im ⧸ (s1_I p K (m + 1)).toAddSubgroup.addSubgroupOf Im) =
      Nat.card (s1_O p K ⧸ s1_I p K 1) := by
  intro Im; obtain ⟨π, hπ0, hπ1⟩ := w13 p K
  have hm0 : ((π ^ m : s1_O p K) : K) ≠ 0 := pow_ne_zero m hπ0
  have hmv : q00 p K ((π ^ m : s1_O p K) : K) = m := by
    simpa only [SubmonoidClass.coe_pow, hπ1, mul_one] using nV_pw p K hπ0 m
  let f : s1_O p K →+ Im ⧸ (s1_I p K (m + 1)).toAddSubgroup.addSubgroupOf Im :=
    AddMonoidHom.mk' (fun a => QuotientAddGroup.mk ⟨a * π ^ m, xa3 p K a hm0 hmv⟩)
      fun a b => by rw [← QuotientAddGroup.mk_add]; exact congrArg _ (Subtype.ext (add_mul a b _))
  have hfs : Function.Surjective f := fun z => by
    obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨a, _, rfl⟩ := x90 p K (k := 0) hm0 hmv hw; exact ⟨a, rfl⟩
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hfs).toEquiv,
    show f.ker = (s1_I p K 1).toAddSubgroup from AddSubgroup.ext fun a =>
      (QuotientAddGroup.eq_zero_iff _).trans (x51 p K a hm0 hmv)]; rfl
private lemma x8f :
    Nat.card (s1_O p K ⧸ s1_I p K 1) = p ^ s1_f p K := by
  let O := s1_O p K; let I := s1_I p K
  have hpow k : Nat.card (O ⧸ I k) = Nat.card (O ⧸ I 1) ^ k := by
    induction k with
    | zero => rw [show I 0 = ⊤ from top_unique fun (x : O) _ =>
        (q28 p K x.1).mp x.2]; exact Nat.card_unique
    | succ m ih =>
      have hr : _ * Nat.card (O ⧸ I m) = Nat.card (O ⧸ I (m + 1)) := AddSubgroup.relIndex_mul_index
        (H := (I (m + 1)).toAddSubgroup) (K := (I m).toAddSubgroup) (w01 p K m.le_succ)
      rw [← hr, AddSubgroup.relIndex, AddSubgroup.index, xa2 p K m, ih, pow_succ']
  let R := PadicInt.subring p; let O' := integralClosure R K; let e := x15 p K
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed ℤ_[p])
  have : IsFractionRing R ℚ_[p] := inferInstanceAs (IsFractionRing ℤ_[p] ℚ_[p])
  have : IsPrincipalIdealRing R := inferInstanceAs (IsPrincipalIdealRing ℤ_[p])
  have : Module.Finite R O' := IsIntegralClosure.finite R ℚ_[p] K O'
  have : IsTorsionFree R O' := .of_smul_eq_zero fun c x h =>
    (mul_eq_zero.mp (show algebraMap ℚ_[p] K c.1 * x.1 = 0 by
      have e := congrArg Subtype.val h; rwa [Algebra.smul_def] at e)).imp
      (fun e => Subtype.ext ((map_eq_zero_iff _ (algebraMap ℚ_[p] K).injective).mp e)) Subtype.ext
  have : Free R O' := free_of_finite_type_torsion_free'
  have := IsIntegralClosure.isLocalization R ℚ_[p] K O'
  let b := Free.chooseBasis R O'; let Ip := span {(p : R)}
  have hsm (y : O') : e (e.symm y * p) = (p : R) • y :=
    Subtype.ext (by change (y : K) * p = _; rw [mul_comm, Algebra.smul_def]; simp)
  let Φ : O →+ (_ → R ⧸ Ip) := AddMonoidHom.mk' (fun x i => mk Ip (b.equivFun (e x) i))
    fun _ _ => funext fun _ => by rw [map_add, map_add, Pi.add_apply, map_add]; rfl
  have hΦs : Function.Surjective Φ := fun g =>
    ⟨e.symm (b.equivFun.symm fun i => (mk_surjective (g i)).choose), funext fun i => by
      change mk Ip (b.equivFun _ i) = _
      rw [e.apply_symm_apply, b.equivFun.apply_symm_apply, (mk_surjective (g i)).choose_spec]⟩
  have hp0 := w0e p K; have hpv := x4f p K
  have hΦk : Φ.ker = (I (q18 p K)).toAddSubgroup := AddSubgroup.ext fun x => ⟨fun hx => by
      choose s hs using fun i => mem_span_singleton.mp (eq_zero_iff_mem.mp (congrFun hx i))
      exact (show e.symm (b.equivFun.symm s) * p = x from e.injective <| (hsm _).trans <|
        b.equivFun.injective <| funext fun i => by
          rw [map_smul, Pi.smul_apply, smul_eq_mul, b.equivFun.apply_symm_apply]
          exact (hs i).symm) ▸ xa3 p K _ hp0 hpv, fun hx => funext fun i => by
      obtain ⟨y, _, rfl⟩ := x90 p K (k := 0) (y := (p : O)) hp0 hpv hx
      change mk Ip (b.equivFun (e (e.symm (e y) * p)) i) = 0
      rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul]
      exact eq_zero_iff_mem.mpr (mem_span_singleton.mpr ⟨_, rfl⟩)⟩
  have hcR : Nat.card (R ⧸ Ip) = p := (Nat.card_congr
    ((quotEquivOfEq PadicInt.maximalIdeal_eq_span_p.symm).trans
      PadicInt.residueField).toEquiv).trans (Nat.card_zmod p)
  have : _root_.Finite (R ⧸ Ip) := Nat.finite_of_card_ne_zero (hcR.symm ▸ hp.out.ne_zero)
  refine Nat.pow_left_injective (fun (h : q18 p K = 0) => (finrank_pos (R := ℚ_[p])
    (M := K)).ne' (by rw [← x1e p K, h, zero_mul])) ?_
  dsimp only; rw [← hpow, show Nat.card (O ⧸ I _) = Nat.card (O ⧸ Φ.ker) by rw [hΦk]; rfl,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦs).toEquiv, Nat.card_pi,
    ← pow_mul, mul_comm, x1e,
    finrank_eq_card_basis (b.localizationLocalization ℚ_[p] (nonZeroDivisors R) K)]; simp only [hcR,
        prod_const, card_univ]
private lemma x50 (hq : 1 < pPowerRootsCard p K) :
    ∃ (s : ℕ) (ζ : K), 1 ≤ s ∧ pPowerRootsCard p K = p ^ s ∧
      IsPrimitiveRoot ζ (p ^ s) ∧ (∀ y : K, y ^ p ≠ ζ) ∧
      (p - 1) ∣ Module.finrank ℚ_[p] K := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hpp := hp.out; have hp1 := hpp.one_lt
  have hdvd (n : ℕ) {ξ : K} (hξ : IsPrimitiveRoot ξ (p ^ (n + 1))) :
      p ^ n * (p - 1) ∣ finrank ℚ_[p] K := by
    let q := p ^ (n + 1); have hq0 : 0 < q := pow_pos hpp.pos (n + 1); have : NeZero q := ⟨hq0.ne'⟩
    have h1 {z : K} (hz : IsPrimitiveRoot z q) : 1 - z ≠ 0 :=
      sub_ne_zero.mpr (hz.ne_one (one_lt_pow₀ hp1 n.succ_ne_zero)).symm
    have hle {a b : K} (ha : IsPrimitiveRoot a q) (hb : IsPrimitiveRoot b q) :
        q00 p K (1 - a) ≤ q00 p K (1 - b) := by
      obtain ⟨m, _, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one; have ha0 := ha.ne_zero hq0.ne'
      have haO := (q28 p K a).mpr (.inr <| ge_of_eq <|
        by simpa [ha.pow_eq_one, nV_1, hq0.ne'] using (nV_pw p K ha0 q).symm)
      have he : 1 - a ^ m = (1 - a) * ∑ i ∈ range m, a ^ i := by linear_combination geom_sum_mul a m
      let sO : s1_O p K := ⟨∑ i ∈ range m, a ^ i, sum_mem fun i _ => pow_mem haO i⟩
      have hs : (sO : K) ≠ 0 := right_ne_zero_of_mul (he ▸ h1 hb)
      rw [he, nV_m p K (h1 ha) hs]; linarith [pr_14 p K hs]
    have hvp : ∀ {S : Finset K}, (∀ z ∈ S, IsPrimitiveRoot z q) →
        q00 p K (∏ z ∈ S, (1 - z)) = #S * q00 p K (1 - ξ) := fun {S} =>
      Finset.induction_on S (by simp [nV_1]) fun z S hz ih h => by
        simp only [mem_insert, forall_eq_or_imp] at h
        rw [prod_insert hz, card_insert_of_notMem hz, nV_m p K (h1 h.1)
          (prod_ne_zero_iff.mpr fun _ hw => h1 (h.2 _ hw)), ih h.2,
          (hle h.1 hξ).antisymm (hle hξ h.1)]; push_cast; ring
    have hv := (x4f p K).symm.trans <| (congrArg (q00 p K) (show (p : K) = _ by
      have h := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hξ)
      simpa [q, cyclotomic_prime_pow_eq_geom_sum hpp, eval_finsetSum, eval_prod] using h)).trans <|
      hvp fun _ => (mem_primitiveRoots hq0).mp
    rw [hξ.card_primitiveRoots, Nat.totient_prime_pow hpp n.succ_pos, Nat.succ_sub_one] at hv
    exact (Int.ofNat_dvd.mp ⟨_, hv⟩).trans ⟨_, (x1e p K).symm⟩
  let Sf := (range (finrank ℚ_[p] K + 1)).filter fun t => ∃ ζ : K, IsPrimitiveRoot ζ (p ^ t)
  have h0 : Sf.Nonempty := ⟨0, mem_filter.mpr ⟨by simp, 1, by simp⟩⟩
  let s := Sf.max' h0; obtain ⟨ζ, hζ⟩ := (mem_filter.mp (Sf.max'_mem h0)).2
  have hord {ξ : K} {n} (hn : ξ ^ p ^ n = 1) : ξ ^ p ^ s = 1 := by
    obtain ⟨k, _, ho⟩ := (Nat.dvd_prime_pow hpp).mp (orderOf_dvd_of_pow_eq_one hn)
    have hk : IsPrimitiveRoot ξ (p ^ k) := ho ▸ IsPrimitiveRoot.orderOf ξ
    refine orderOf_dvd_iff_pow_eq_one.mp (ho ▸ Nat.pow_dvd_pow p (Sf.le_max' k (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), ξ, hk⟩)))
    rcases k with _ | m; · exact Nat.zero_le _
    exact (Nat.succ_le_of_lt (Nat.lt_pow_self hp1)).trans ((Nat.le_mul_of_pos_right _
      (Nat.sub_pos_of_lt hp1)).trans (Nat.le_of_dvd finrank_pos (hdvd m hk)))
  have hc : pPowerRootsCard p K = p ^ s := by
    have : NeZero (p ^ s) := ⟨pow_ne_zero s hpp.ne_zero⟩
    exact (Nat.card_congr (Equiv.ofBijective (fun j : Fin (p ^ s) =>
      (⟨ζ ^ j.1, s, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩ :
        {ξ : K | ∃ n : ℕ, ξ ^ p ^ n = 1}))
      ⟨fun i j h => Fin.ext (hζ.pow_inj i.2 j.2 (congrArg Subtype.val h)), fun ⟨_, _, hn⟩ =>
        let ⟨j, hj, e⟩ := hζ.eq_pow_of_pow_eq_one (hord hn); ⟨⟨j, hj⟩, Subtype.ext e⟩⟩)).symm.trans
      (Nat.card_fin _)
  have hs1 : 1 ≤ s := by_contra fun _ => by rw [hc, show s = 0 by omega, pow_zero] at hq; omega
  have hsp : p ^ (s - 1) * p = p ^ s := by rw [← pow_succ, Nat.sub_add_cancel hs1]
  exact ⟨s, ζ, hs1, hc, hζ, fun y hy => Nat.not_dvd_of_pos_of_lt (pow_pos hpp.pos _)
    ((Nat.pow_lt_pow_iff_right hp1).mpr (by omega)) (hζ.dvd_of_pow_eq_one (p ^ (s - 1)) (by
      rw [← hy, ← pow_mul, mul_comm, hsp]
      exact hord (n := s + 1) (by rw [pow_succ', pow_mul, hy, hζ.pow_eq_one]))),
    by
      simpa only [pow_zero, one_mul] using hdvd 0 (hζ.pow (pow_pos hpp.pos s) (by rw [pow_one,
        ← hsp, mul_comm]))⟩
private noncomputable def s1_U (n : ℕ) (_ : 1 ≤ n) : Subgroup (s1_O p K)ˣ where
  carrier := {u | (u : s1_O p K) - 1 ∈ s1_I p K n}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    let O := s1_O p K; change (a : O) * b - 1 ∈ s1_I p K n
    rw [show (a : O) * b - 1 = (a - 1) * b + (b - 1) by ring]
    exact add_mem (mul_mem_right _ _ ha) hb
  inv_mem' {a} ha := by
    let O := s1_O p K
    have h : (↑a⁻¹ : O) * a = 1 := congrArg Units.val (inv_mul_cancel a)
    change (↑a⁻¹ : O) - 1 ∈ s1_I p K n
    rw [show (↑a⁻¹ : O) - 1 = -(↑a⁻¹ : O) * (a - 1) by linear_combination h]
    exact mul_mem_left _ _ ha
private lemma s1_mkU {n : ℕ} (hn : 1 ≤ n) (x : s1_O p K)
    (hx : x ∈ s1_I p K n) :
    ∃ u : (s1_O p K)ˣ, (u : s1_O p K) = 1 + x ∧ u ∈ s1_U p K n hn := by
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hne : 1 + (x : K) ≠ 0 := fun h => by
    have h1 := eq_neg_of_add_eq_zero_right h
    have := hx.resolve_left (h1.symm ▸ neg_ne_zero.mpr one_ne_zero)
    rw [h1, x5e, nV_1] at this; omega
  obtain ⟨u, hu⟩ := (x08 p K (1 + x)).mpr ⟨hne, by
    change q00 p K (1 + (x : K)) = 0
    rcases eq_or_ne (x : K) 0 with h0 | h0; · simp only [h0, add_zero, nV_1]
    have hx1 := hx.resolve_left h0
    have h1 := x39 p K one_ne_zero h0 hne; rw [nV_1] at h1
    have h2 := x39 p K hne (neg_ne_zero.mpr h0)
      ((add_neg_cancel_right (1 : K) (x : K)).symm ▸ one_ne_zero)
    rw [add_neg_cancel_right, nV_1, x5e] at h2
    exact le_antisymm (by_contra fun _ => not_lt_of_ge h2 (lt_min (by omega) (by omega)))
      (by omega)⟩
  exact ⟨u, hu, show (u : s1_O p K) - 1 ∈ _ by simpa only [hu, add_sub_cancel_left] using hx⟩
private lemma s1_pStep {n : ℕ} (hn : 1 ≤ n) :
    ((s1_U p K (n + 1) (by omega)).subgroupOf (s1_U p K n hn)).index =
      p ^ s1_f p K := by
  let O := s1_O p K; let Un := s1_U p K n hn
  let In := (s1_I p K n).toAddSubgroup; let In1 := (s1_I p K (n + 1)).toAddSubgroup
  let φ : Un →* Multiplicative (In ⧸ In1.addSubgroupOf In) :=
    ⟨⟨fun u => ofAdd (QuotientAddGroup.mk ⟨(u.1 : O) - 1, u.2⟩), ofAdd.injective.eq_iff.mpr
      ((QuotientAddGroup.eq_zero_iff _).mpr (by change (1 : O) - 1 ∈ s1_I p K (n + 1); simp only
        [sub_self, zero_mem]))⟩,
    fun a b => by
      rw [← ofAdd_add, ← QuotientAddGroup.mk_add, ofAdd.injective.eq_iff,
        QuotientAddGroup.eq_iff_sub_mem]
      change ((a.1 : O) * b.1 - 1) - (((a.1 : O) - 1) + ((b.1 : O) - 1)) ∈ s1_I p K (n + 1)
      rw [show ∀ x y : O, (x * y - 1) - ((x - 1) + (y - 1)) = (x - 1) * (y - 1) by intros; ring]
      refine or_iff_not_imp_left.mpr fun h => ?_
      have h1 := left_ne_zero_of_mul h; have h2 := right_ne_zero_of_mul h
      have ha : (n : ℤ) ≤ q00 p K (((a.1 : O) : K) - 1) := a.2.resolve_left h1
      have hb : (n : ℤ) ≤ q00 p K (((b.1 : O) : K) - 1) := b.2.resolve_left h2
      exact (by push_cast; omega : ((n + 1 : ℕ) : ℤ) ≤ _).trans_eq (nV_m p K h1 h2).symm⟩
  have hfs : Function.Surjective φ := fun q => by
    obtain ⟨⟨x, hx⟩, hq⟩ := QuotientAddGroup.mk_surjective (toAdd q)
    obtain ⟨u, hv, hm⟩ := s1_mkU p K hn x hx; exact ⟨⟨u, hm⟩, toAdd.injective (by
      change QuotientAddGroup.mk ⟨(u : O) - 1, _⟩ = toAdd q; simp only [hv, add_sub_cancel_left,
          hq])⟩
  rw [show (s1_U p K (n + 1) _).subgroupOf Un = φ.ker from Subgroup.ext fun u =>
      (ofAdd.injective.eq_iff.trans (QuotientAddGroup.eq_zero_iff (N := In1.addSubgroupOf In)
        (⟨(u.1 : O) - 1, u.2⟩ : In))).symm,
    index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hfs).toEquiv]
  exact (xa2 p K n).trans (x8f p K)
private lemma s1_pAdd {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, ((s1_U p K (n + k) (by omega)).subgroupOf (s1_U p K n hn)).index =
      (p ^ s1_f p K) ^ k
  | 0 => relIndex_self (H := s1_U p K n hn)
  | k + 1 => by
    have hs : ∀ t (ht : t = n + k + 1), (s1_U p K t (by omega)).relIndex
        (s1_U p K (n + k) (by omega)) = p ^ s1_f p K := by
      rintro _ rfl; exact s1_pStep p K (by omega)
    rw [← relIndex, ← relIndex_mul_relIndex _ (s1_U p K (n + k) (by omega)) _
      (fun _ h => w01 p K (by omega) h) (fun _ h => w01 p K (by omega) h),
      hs _ (by omega), relIndex, s1_pAdd hn k, pow_succ']
private lemma x10 {k : ℕ} (hk : q18 p K + 1 ≤ k)
    {x : s1_O p K} (hx : x ∈ s1_I p K k) :
    (1 + x) ^ p - 1 - (p : s1_O p K) * x ∈ s1_I p K (q18 p K + (k + 1)) := by
  have hpw {j m : ℕ} (hj : 1 ≤ j) (hm : m ≤ j * k) : x ^ j ∈ s1_I p K m :=
    or_iff_not_imp_left.mpr fun h0 => by
      have hx0 : (x : K) ≠ 0 := fun h => h0 (by change (x : K) ^ j = 0; rw [h, zero_pow (by omega)])
      change (m : ℤ) ≤ q00 p K ((x : K) ^ j); rw [nV_pw p K hx0]
      exact (Nat.cast_le.mpr hm).trans
        (by simpa only [Nat.cast_mul]
            using mul_le_mul_of_nonneg_left (hx.resolve_left hx0) (Nat.cast_nonneg j))
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [add_comm 1 x, add_pow, sum_range_succ, sum_range_succ', sum_range_succ']
  simp only [one_pow, mul_one, zero_add, pow_zero, pow_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one]
  rw [sub_sub, show ∀ s : s1_O (q + 2) K, s + x * ↑(q + 2) + 1 + x ^ (q + 2) -
    (1 + ↑(q + 2) * x) = s + x ^ (q + 2) from fun _ => by ring]
  refine add_mem (sum_mem fun j hj => ?_) (hpw (by omega) (by nlinarith))
  obtain ⟨c, hc⟩ := hp.out.dvd_choose_self (by omega) (Nat.add_lt_add_right (mem_range.mp hj) 2)
  rw [hc, Nat.cast_mul, mul_comm ((q + 2 : ℕ) : s1_O (q + 2) K), ← mul_assoc]
  exact (x51 (q + 2) K _ (w0e _ K) (x4f _ K)).mpr
    (mul_mem_right _ _ (hpw (by omega) (by nlinarith)))
private lemma x7a (m : ℕ) (w : s1_O p K) (a : ℕ → s1_O p K)
    (h1 : ∀ k, a k - 1 ∈ s1_I p K m) (ht : ∀ k t, a (k + t) - a k ∈ s1_I p K k)
    (hw : ∀ k, w - a k ^ p ∈ s1_I p K k) :
    ∃ u : K, (u - 1 = 0 ∨ (m : ℤ) ≤ q00 p K (u - 1)) ∧ u ^ p = w := by
  let _ : NormedField K := spectralNorm.normedField ℚ_[p] K
  let d := finrank ℚ_[p] K; have hd : 0 < d := finrank_pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let r : ℝ := (p : ℝ)⁻¹ ^ s1_f p K
  have hr : r < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1)
    (x67 p K).1.ne'
  have hbd {k : ℕ} {z : K} : z = 0 ∨ (k : ℤ) ≤ q00 p K z ↔ ‖z‖ ^ d ≤ r ^ k := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [true_or, norm_zero, zero_pow hd.ne', true_iff]; positivity
    rw [show ‖z‖ = spectralNorm ℚ_[p] K z from rfl, w07 p K hz,
      show r ^ k = (p : ℝ) ^ (-((s1_f p K * k : ℕ) : ℤ)) by
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← pow_mul], zpow_le_zpow_iff_right₀ hp1,
      neg_le_neg_iff, w00, Nat.cast_mul, mul_le_mul_iff_right₀ (w1a p K)]
    exact or_iff_right hz
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (show CauchySeq fun k => (a k : K) from
    Metric.cauchySeq_iff'.mpr fun ε hε =>
      let ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos hε d) hr
      ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ d hε.le <| by
        rw [dist_eq_norm]; exact (hbd.mp (Nat.add_sub_cancel' hk ▸ ht N (k - N))).trans_lt hN⟩)
  exact ⟨u, hbd.mpr (le_of_tendsto ((hu.sub tendsto_const_nhds).norm.pow d)
    (.of_forall fun k => hbd.mp (h1 k))), (sub_eq_zero.mp <| norm_eq_zero.mp <|
      eq_zero_of_pow_eq_zero <| le_antisymm
        (le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hu.pow p)).norm.pow d)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr)
          (.of_forall fun k => hbd.mp (hw k))) (by positivity)).symm⟩
private lemma s1_uBij (hodd : Odd p) :
    let e := q18 p K
    let m := e + 1
    (∀ u ∈ s1_U p K m (by omega), u ^ p ∈ s1_U p K (m + e) (by omega)) ∧
    (∀ u ∈ s1_U p K m (by omega), u ^ p = 1 → u = 1) ∧
    (∀ w ∈ s1_U p K (m + e) (by omega), ∃ u ∈ s1_U p K m (by omega), u ^ p = w) := by
  intro e m; let _ := hodd; let O := s1_O p K
  have hp0 := w0e p K; have hpv := x4f p K
  refine ⟨fun u hu => ?_, fun u hu hup => by_contra fun hne => ?_, fun w hw => ?_⟩
  · have h := add_mem (w01 p K (by omega) (x10 p K le_rfl hu))
      (mul_comm (p : O) _ ▸ add_comm e m ▸ (x51 p K ((u : O) - 1) hp0 hpv).mpr hu)
    rwa [sub_add_cancel, add_sub_cancel] at h
  · have hx0 : (((u : O) - 1 : O) : K) ≠ 0 :=
      fun h => hne (Units.ext (Subtype.ext (sub_eq_zero.mp h)))
    have hxv := hu.resolve_left hx0; have hk := Int.toNat_of_nonneg (le_trans (by positivity) hxv)
    have hr := neg_mem (x10 p K (by exact_mod_cast hk ▸ hxv) (.inr hk.le))
    rw [add_sub_cancel, show (u : O) ^ p - 1 = 0 by
      change ((u ^ p : Oˣ) : O) - 1 = 0; simp only [hup, Units.val_one,
          sub_self], zero_sub, neg_neg, mul_comm] at hr
    have := ((x51 p K _ hp0 hpv).mp hr).resolve_left hx0; push_cast at this; omega
  · let Um := s1_U p K m (by omega); let U (k : ℕ) := s1_U p K (e + (m + k)) (by omega)
    have hst (k u) (hu : u ∈ Um) (hv : w * (u ^ p)⁻¹ ∈ U k) : ∃ u' ∈ Um,
        (u' : O) - u ∈ s1_I p K (m + k) ∧ w * (u' ^ p)⁻¹ ∈ U (k + 1) := by
      obtain ⟨x, hxk, hxp⟩ := x90 p K (y := (p : O)) hp0 hpv hv
      obtain ⟨δ, hδv, hδm⟩ := s1_mkU p K (by omega) x hxk; let d : O := ↑(δ ^ p)⁻¹
      refine ⟨u * δ, mul_mem hu (w01 p K (by omega) hδm), by
        simpa [Units.val_mul, hδv, mul_add] using mul_mem_left _ (u : O) hxk, ?_⟩
      change ((w * ((u * δ) ^ p)⁻¹ : Oˣ) : O) - 1 ∈ s1_I p K (e + (m + k + 1))
      rw [mul_pow, mul_inv_rev, mul_comm (δ ^ p)⁻¹, ← mul_assoc, Units.val_mul,
        show ((w * (u ^ p)⁻¹ : Oˣ) : O) * d - 1 = -d * ((1 + x) ^ p - 1 - p * x) by
          have hd : (1 + x) ^ p * d = 1 := hδv ▸ congrArg Units.val (mul_inv_cancel (δ ^ p))
          linear_combination d * hxp.symm + hd]
      exact mul_mem_left _ _ (x10 p K (by omega) hxk)
    let seq : ∀ k, {u : Oˣ // u ∈ Um ∧ w * (u ^ p)⁻¹ ∈ U k} := Nat.rec
      ⟨1, one_mem _, by rw [one_pow, inv_one, mul_one]; change w ∈ s1_U p K (e + m) _
                        simpa only [add_comm e m] using hw⟩
      fun k s => let h := hst k s.1 s.2.1 s.2.2; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
    obtain ⟨uK, hum, hup⟩ := x7a p K m w (fun k => (seq k).1) (fun k => (seq k).2.1)
      (fun k t => w01 p K (k.le_add_left m) <| by
        induction t with
        | zero => simp only [Nat.add_zero, sub_self, zero_mem]
        | succ t ih =>
          have h := add_mem (w01 p K (by omega)
            (hst _ _ (seq (k + t)).2.1 (seq (k + t)).2.2).choose_spec.2.1) ih
          rw [sub_add_sub_cancel] at h; rwa [← add_assoc])
      fun k => w01 p K (show k ≤ e + (m + k) by omega) <| by
        rw [show (w : O) - ((seq k).1 : O) ^ p =
          (((w * ((seq k).1 ^ p)⁻¹ : Oˣ) : O) - 1) * ((seq k).1 ^ p : Oˣ) by
            rw [sub_mul, one_mul, ← Units.val_mul, inv_mul_cancel_right]; rfl]
        exact mul_mem_right _ _ (seq k).2.2
    obtain ⟨uL, hv, hm⟩ := s1_mkU p K (by omega)
      ⟨uK - 1, (q28 p K _).mpr (hum.imp_right (le_trans (by positivity)))⟩ hum
    exact ⟨uL, hm, Units.ext (Subtype.ext (by
      change ((uL : O) : K) ^ p = w; simpa [congrArg Subtype.val hv] using hup))⟩
private lemma x44 :
    _root_.Finite (s1_O p K ⧸ s1_I p K 1) ∧
    Nontrivial (s1_O p K ⧸ s1_I p K 1) ∧
    (∀ x : s1_O p K ⧸ s1_I p K 1, x ≠ 0 →
      ∃ u : (s1_O p K)ˣ, mk (s1_I p K 1) u = x) ∧
    (∀ x : (s1_O p K ⧸ s1_I p K 1)ˣ, x ^ p = 1 → x = 1) := by
  let O := s1_O p K; let I1 := s1_I p K 1
  have hlift (x : O ⧸ I1) (hx : x ≠ 0) : ∃ u : Oˣ, mk I1 u = x := by
    obtain ⟨a, rfl⟩ := mk_surjective x; have hn := mt eq_zero_iff_mem.mpr hx
    have ha : (a : K) ≠ 0 := fun h => hn (.inl h); have := pr_14 p K ha
    exact ((x08 p K a).mpr
      ⟨ha, by_contra fun _ => hn (.inr (by omega))⟩).imp fun _ => congrArg _
  have : I1.IsMaximal := maximal_of_isField I1 ⟨⟨0, 1, fun h => by
    have : (1 : ℤ) ≤ q00 p K 1 := (eq_zero_iff_mem.mp h.symm).resolve_left (by simp)
    rw [nV_1] at this; omega⟩, mul_comm, fun hx => let ⟨u, hu⟩ := hlift _ hx
      ⟨mk I1 (u⁻¹ : Oˣ), by rw [← hu, ← map_mul, Units.mul_inv, map_one]⟩⟩
  let _ := Ideal.Quotient.field I1; have hcr := x8f p K
  have hf := Nat.finite_of_card_ne_zero (hcr.symm ▸ pow_ne_zero _ hp.out.ne_zero)
  refine ⟨hf, inferInstance, hlift, fun x hxp => ?_⟩; classical let _ := Fintype.ofFinite (O ⧸ I1)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (x67 p K).1.ne'
  refine Units.ext ((FiniteField.pow_card (x : O ⧸ I1)).symm.trans ?_)
  rw [← Nat.card_eq_fintype_card, hcr, ht, pow_succ', pow_mul (x : O ⧸ I1),
    ← Units.val_pow_eq_pow_val, hxp, Units.val_one, one_pow]
private lemma s1_u1Idx (hodd : Odd p) (hq : 1 < pPowerRootsCard p K) :
    (powMonoidHom p : s1_U p K 1 le_rfl →* s1_U p K 1 le_rfl).range.index =
      p ^ (finrank ℚ_[p] K + 1) := by
  let O := s1_O p K; let U1 := s1_U p K 1 le_rfl
  let P : U1 →* U1 := powMonoidHom p; obtain ⟨_, _, _, hrinj⟩ := x44 p K
  obtain ⟨s, ζq, hs1, _, hζq, _, _⟩ := x50 p K hq
  set ζ := ζq ^ p ^ (s - 1); have hζ : IsPrimitiveRoot ζ p :=
    hζq.pow (pow_pos hp.out.pos s) (by rw [← pow_succ, Nat.sub_add_cancel hs1])
  let val (t : P.ker) : K := ((t.1.1 : O) : K)
  have hvi : Function.Injective val := fun a b (h : ((a.1.1 : O) : K) = _) =>
    Subtype.ext (Subtype.ext (Units.ext (Subtype.ext h)))
  let π1 : Oˣ →* (O ⧸ s1_I p K 1)ˣ := Units.map (mk (s1_I p K 1)).toMonoidHom
  have hζ0 := hζ.ne_zero hp.out.ne_zero
  obtain ⟨u, hu⟩ := x5a p K hζ0 ((mul_eq_zero.mp ((nV_pw p K hζ0 p).symm.trans
    (hζ.pow_eq_one.symm ▸ nV_1 p K))).resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hup : u ^ p = 1 := Units.ext (Subtype.ext (by
    change ((u : O) : K) ^ p = 1; rw [hu, hζ.pow_eq_one]))
  have hm : (u : O) - 1 ∈ s1_I p K 1 := eq_zero_iff_mem.mp (by
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val (hrinj (π1 u) (by rw [← map_pow, hup, map_one])))
  have huP : P ⟨u, hm⟩ = 1 := Subtype.ext
    (by rw [powMonoidHom_apply, SubmonoidClass.coe_pow]; exact hup)
  let uζ : P.ker := ⟨⟨u, hm⟩, huP⟩; let φ (j : Fin p) : P.ker := uζ ^ j.1
  have hφ (j : Fin p) : val (φ j) = ζ ^ j.1 := by
    rw [show val (φ j) = (((uζ.1 ^ j.1 : U1).1 : O) : K) by rw [← SubmonoidClass.coe_pow],
      SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, hu]
  have hup1 (v : P.ker) : val v ^ p = 1 := by
    rw [← SubmonoidClass.coe_pow, ← Units.val_pow_eq_pow_val, ← SubmonoidClass.coe_pow]
    exact congrArg (fun t : U1 => ((t.1 : O) : K)) v.2
  have hck : Nat.card P.ker = p := (Nat.card_congr (Equiv.ofBijective φ
    ⟨fun i j h => Fin.ext (hζ.pow_inj i.2 j.2 ((hφ i).symm.trans
      ((congrArg val h).trans (hφ j)))), fun v =>
      let ⟨j, hj, e⟩ := hζ.eq_pow_of_pow_eq_one (hup1 v)
      ⟨⟨j, hj⟩, hvi ((hφ ⟨j, hj⟩).trans e)⟩⟩)).symm.trans (Nat.card_fin p)
  let e := q18 p K; let d := finrank ℚ_[p] K
  obtain ⟨hmm, hinj, hsurj⟩ := s1_uBij p K hodd
  have he1 : 1 ≤ e + 1 := Nat.le_add_left 1 e
  have he2 : 1 ≤ e + 1 + e := Nat.le_add_right_of_le he1
  let Um := (s1_U p K (e + 1) he1).subgroupOf U1
  have hmap : Um.map P = (s1_U p K (e + 1 + e) he2).subgroupOf U1 :=
    le_antisymm (map_le_iff_le_comap.mpr fun u hu => by
      change (P u).1 ∈ s1_U p K (e + 1 + e) he2
      rw [powMonoidHom_apply, SubmonoidClass.coe_pow]; exact hmm u.1 hu)
      fun u hu => let ⟨v, hv, hvp⟩ := hsurj u.1 hu
        ⟨⟨v, w01 p K he1 hv⟩, hv,
          Subtype.ext (by rw [powMonoidHom_apply, SubmonoidClass.coe_pow]; exact hvp)⟩
  have hki : (Um ⊔ P.ker).index * p = Um.index := by
    have h0 : Um.subgroupOf P.ker = ⊥ := eq_bot_iff.mpr fun ⟨u, hk⟩ hm =>
      Subtype.ext (Subtype.ext (hinj u.1 hm (by
        rw [← SubmonoidClass.coe_pow]; exact congrArg Subtype.val hk)))
    rw [← relIndex_mul_index (le_sup_left : Um ≤ _), mul_comm, relIndex_sup_left, relIndex, h0,
      index_bot, hck]
  have hd : (p ^ s1_f p K) ^ e = p ^ d := by
    rw [← pow_mul, mul_comm, x1e]
  have hpa : ∀ m k, m = 1 + k → ∀ hm,
      ((s1_U p K m hm).subgroupOf U1).index = (p ^ s1_f p K) ^ k := by
    rintro _ k rfl _; exact s1_pAdd p K le_rfl k
  have h1 : Um.index = p ^ d := (hpa _ e (add_comm e 1) _).trans hd
  have h2 : (Um.map P).index = p ^ d * p ^ d := (congrArg Subgroup.index hmap).trans
    ((hpa _ (e + e) (by omega) _).trans (by rw [pow_add, hd]))
  have hi := congrArg (· * p) (Um.index_map P)
  rw [h2, mul_right_comm (Um ⊔ P.ker).index, hki, h1, mul_assoc, ← pow_succ] at hi
  exact mul_left_cancel₀ (pow_ne_zero d hp.out.ne_zero) hi.symm
private lemma s1_uIdx (hodd : Odd p) (hq : 1 < pPowerRootsCard p K) :
    (powMonoidHom p : (s1_O p K)ˣ →* (s1_O p K)ˣ).range.index =
      p ^ (finrank ℚ_[p] K + 1) := by
  let O := s1_O p K; let U1 := s1_U p K 1 le_rfl; let I1 := s1_I p K 1
  let red : Oˣ →* (O ⧸ I1)ˣ := Units.map (mk I1).toMonoidHom
  have hred u : red u = 1 ↔ u ∈ U1 :=
    Units.ext_iff.trans (show mk I1 u = mk I1 1 ↔ _ from Ideal.Quotient.eq)
  obtain ⟨_, _, hlift, hrinj⟩ := x44 p K
  have hs : Function.Surjective (fun z : (O ⧸ I1)ˣ => z ^ p) :=
    _root_.Finite.injective_iff_surjective.mp fun a b (h : a ^ p = b ^ p) =>
      eq_of_mul_inv_eq_one (hrinj (a * b⁻¹) (Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, ← Units.val_pow_eq_pow_val, h,
          Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, Units.val_one, one_pow])))
  let P : Oˣ →* Oˣ := powMonoidHom p; have hsup : U1 ⊔ P.range = ⊤ := top_unique fun u _ => by
    obtain ⟨z, hz : z ^ p = red u⟩ := hs (red u); obtain ⟨v, hv⟩ := hlift z z.ne_zero
    exact inv_mul_cancel_right u (v ^ p) ▸ mul_mem_sup ((hred _).mp (by
      rw [map_mul, map_inv, map_pow, show red v = z from Units.ext hv, hz, mul_inv_cancel]))
      ⟨v, rfl⟩
  rw [← relIndex_top_right, ← hsup, relIndex_sup_right, relIndex,
    show P.range.subgroupOf U1 = (powMonoidHom p : U1 →* U1).range from Subgroup.ext fun u =>
      ⟨fun ⟨v, (hv : v ^ p = u.1)⟩ => ⟨⟨v, (hred v).mp (hrinj (red v)
        (by rw [← map_pow, hv, (hred u.1).mpr u.2]))⟩,
          Subtype.ext (by rw [powMonoidHom_apply, SubmonoidClass.coe_pow]; exact hv)⟩,
       fun ⟨v, hv⟩ => ⟨v.1, by
        change v.1 ^ p = u.1
        rw [← SubmonoidClass.coe_pow]; exact congrArg Subtype.val hv⟩⟩, s1_u1Idx p K hodd hq]

/-- Local Kummer rank: `|Kˣ / (Kˣ)^p| = p ^ ([K : ℚ_[p]] + 2)` for odd `p` and `q > 1`. -/
theorem local_kummer_rank_eq (hodd : Odd p) (hq : 1 < pPowerRootsCard p K) :
    Nat.card (Kˣ ⧸ kthPowerSubgroup p K) = p ^ (Module.finrank ℚ_[p] K + 2) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; let O := s1_O p K; let nv := q00 p K
  obtain ⟨π, hπ0, hπ1⟩ := w13 p K; let πU := Units.mk0 (π : K) hπ0
  have hπz (k : ℤ) : q00 p K (πU ^ k : Kˣ) = k := by
    simpa only [πU, Units.val_zpow_eq_zpow_val, Units.val_mk0, hπ1, mul_one] using w08 p K hπ0 k
  let vH : Kˣ →* Multiplicative (ZMod p) := ⟨⟨fun x => ofAdd (nv x : ZMod p),
    by simp only [Units.val_one, nV_1, Int.cast_zero, ofAdd_zero, nv]⟩, fun x y => by
      simp only [Units.val_mul, nV_m p K x.ne_zero y.ne_zero, Int.cast_add, ofAdd_add, nv]⟩
  have hvs : Function.Surjective vH := fun z => ⟨πU ^ (toAdd z).val, by
    change ofAdd (q00 p K (πU ^ ((toAdd z).val : ℤ) : Kˣ) : ZMod p) = z
    rw [hπz, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩
  let PK := kthPowerSubgroup p K; let ι : Oˣ →* Kˣ := Units.map O.subtype.toMonoidHom
  have hle : PK ≤ vH.ker := fun _ ⟨y, hy⟩ => by
    subst hy; change ofAdd (nv ((y : K) ^ p) : ZMod p) = 1
    simp [nv, nV_pw p K y.ne_zero, ofAdd_zero]
  have hu0 (u : Oˣ) : nv u = 0 := ((x08 p K u).mp u.isUnit).2
  have hsup : ι.range ⊔ PK = vH.ker := le_antisymm
    (sup_le (fun _ ⟨u, hu⟩ => hu ▸ by simp [vH, ι, hu0 u, ofAdd_zero]) hle) fun x hx => by
      obtain ⟨k, hk : q00 p K x = _⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        (ofAdd.injective hx)
      let y := (πU ^ k) ^ p; obtain ⟨u, hu⟩ := x5a p K (x * y⁻¹).ne_zero (by
        rw [Units.val_mul, Units.val_inv_eq_inv_val,
          nV_m p K x.ne_zero (inv_ne_zero y.ne_zero), q1a p K y.ne_zero]; rw [hk,
          Units.val_pow_eq_pow_val, nV_pw p K (Units.ne_zero _), hπz, add_neg_cancel])
      exact inv_mul_cancel_right x y ▸ (Units.ext hu : ι u = _) ▸ mul_mem_sup ⟨u, rfl⟩ ⟨πU ^ k, rfl⟩
  have hcom : PK.comap ι = (powMonoidHom p : Oˣ →* Oˣ).range := Subgroup.ext fun u =>
    ⟨fun ⟨y, (hy : y ^ p = ι u)⟩ => by
      have hv := (nV_pw p K y.ne_zero p).symm.trans
        ((congrArg (fun z : Kˣ => nv z) hy).trans (hu0 u))
      obtain ⟨v, hvu⟩ := x5a p K y.ne_zero (by simpa [hp.out.ne_zero] using hv)
      exact ⟨v, Units.ext (Subtype.ext (by
        change ((v : O) : K) ^ p = u; rw [hvu]; exact congrArg Units.val hy))⟩,
     fun ⟨v, hv⟩ => ⟨ι v, hv ▸ (map_pow ι v p).symm⟩⟩
  rw [← index_eq_card, ← relIndex_mul_index hle, index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective vH hvs).toEquiv,
    show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p, ← hsup, relIndex_sup_right,
    MonoidHom.range_eq_map, ← relIndex_comap, relIndex_top_right, hcom,
    s1_uIdx p K hodd hq, ← pow_succ]

end LocalFieldDVR

section HeisenbergKummer

open Polynomial IntermediateField Finset Subgroup Module

/-- The finite Heisenberg group `Heis_3(𝔽_p)` on `(ZMod p)^3`. -/
def HeisenbergFp (p : ℕ) : Type :=
  ZMod p × ZMod p × ZMod p
private lemma pr_00 {p : ℕ} {x y : HeisenbergFp p} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1)
    (h3 : x.2.2 = y.2.2) : x = y := Prod.ext h1 (Prod.ext h2 h3)

instance instGroupHeisenbergFp (p : ℕ) : Group (HeisenbergFp p) where
  one := (0, 0, 0); inv x := (-x.1, -x.2.1, -x.2.2 + x.1 * x.2.1)
  mul x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1)
  mul_assoc x y z := Prod.ext (add_assoc x.1 y.1 z.1) <| Prod.ext (add_assoc x.2.1 y.2.1 z.2.1) <|
    show x.2.2 + y.2.2 + x.1 * y.2.1 + z.2.2 + (x.1 + y.1) * z.2.1 =
      x.2.2 + (y.2.2 + z.2.2 + y.1 * z.2.1) + x.1 * (y.2.1 + z.2.1) from (congrArg₂ (· + ·)
        (add_right_comm (x.2.2 + y.2.2) (x.1 * y.2.1) z.2.2) ((add_mul x.1 y.1 z.2.1).trans
          (add_comm _ _))).trans <| (add_add_add_comm _ _ _ _).trans <| congrArg₂ (· + ·)
            ((congrArg (· + _) (add_assoc x.2.2 ..)).trans (add_assoc x.2.2 ..)) (mul_add ..).symm
  one_mul x := Prod.ext (zero_add x.1) <| Prod.ext (zero_add x.2.1) <|
    (congrArg (_ + ·) (zero_mul x.2.1)).trans ((add_zero _).trans (zero_add x.2.2))
  mul_one x := Prod.ext (add_zero x.1) <| Prod.ext (add_zero x.2.1) <|
    (congrArg (_ + ·) (mul_zero x.1)).trans ((add_zero _).trans (add_zero x.2.2))
  inv_mul_cancel x := Prod.ext (neg_add_cancel x.1) <| Prod.ext (neg_add_cancel x.2.1) <| (congrArg₂
    (· + ·) (neg_add_cancel_comm x.2.2 _) (neg_mul x.1 x.2.1)).trans (add_neg_cancel _)
private lemma pr_01 (p : ℕ) (x : HeisenbergFp p) : ∀ n : ℕ, x ^ n = ((n : ZMod p) * x.1,
    (n : ZMod p) * x.2.1, (n : ZMod p) * x.2.2 + ((n * (n - 1) / 2 : ℕ) : ZMod p) * (x.1 * x.2.1))
  | 0 => pr_00 (by simp; rfl) (by simp; rfl) (by simp; rfl)
  | n + 1 => by rw [pow_succ, pr_01 p x n, ← Nat.choose_two_right, ← Nat.choose_two_right,
                  Nat.choose_succ_succ', Nat.choose_one_right]; refine pr_00 ?_ ?_ ?_ <;>
                  (change _ + _ = _; push_cast; ring)
private lemma hFp_p (p : ℕ) (hodd : Odd p) (x : HeisenbergFp p) :
    x ^ p = 1 := by
  obtain ⟨r, hr⟩ := hodd; rw [pr_01, show p * (p - 1) / 2 = p * r by
    rw [show p - 1 = 2 * r by omega, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]]
  exact pr_00 (by simp; rfl) (by simp; rfl) (by simp; rfl)
private lemma pr_06 (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (HeisenbergFp p) = p ^ 3 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; simp [HeisenbergFp, pow_three]

/-- The central subgroup `{(0, 0, c)}` of `HeisenbergFp p`. -/
def heisenbergCenter (p : ℕ) : Subgroup (HeisenbergFp p) where
  carrier := {x | x.1 = 0 ∧ x.2.1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' ha hb := ⟨(congrArg₂ (· + ·) ha.1 hb.1).trans (add_zero (0 : ZMod p)),
    (congrArg₂ (· + ·) ha.2 hb.2).trans (add_zero (0 : ZMod p))⟩
  inv_mem' ha := ⟨(congrArg Neg.neg ha.1).trans (neg_zero : -(0 : ZMod p) = 0),
    (congrArg Neg.neg ha.2).trans (neg_zero : -(0 : ZMod p) = 0)⟩
private lemma pr_07 (p : ℕ) :
    heisenbergCenter p ≤ Subgroup.center (HeisenbergFp p) := fun _ ⟨h1, h2⟩ =>
  mem_center_iff.mpr fun g => pr_00 (by change g.1 + _ = _ + g.1; simp [h1])
    (by change g.2.1 + _ = _ + g.2.1; simp only [h2, add_zero, zero_add])
    (by change g.2.2 + _ + g.1 * _ = _ + g.2.2 + _ * g.2.1; simp only [add_comm, h2, mul_zero,
        add_zero, h1, zero_mul])
private lemma q11 {p : ℕ} (hp : p ≠ 0) {K : Type*} [Field K] {a : K}
    (ha : ∀ y : K, y ^ p ≠ a) : a ≠ 0 := fun h => ha 0 (h.symm ▸ zero_pow hp)
private lemma q2d {p : ℕ} (hp : p ≠ 0) {K F : Type*} [Field K] [Field F] [Algebra K F]
    {a : K} (ha : a ≠ 0) {x : F} (hx : x ^ p = algebraMap K F a) : x ≠ 0 := fun h =>
  ha ((algebraMap K F).injective (by rw [map_zero, ← hx, h, zero_pow hp]))
private lemma q10 {K A B F : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Semiring B]
    [Algebra K B] [FunLike F A B] [AlgHomClass F K A B] (f : F) (c : K) (x : A) :
    f (c • x) = c • f x := by simp only [Algebra.smul_def, map_mul, AlgHomClass.commutes]
private lemma w1c {K F : Type*} [Field K] [Field F] [Algebra K F] (a : K) (x : F) (n : ℕ) :
    (a • x) ^ n = a ^ n • x ^ n := by simp only [Algebra.smul_def, mul_pow, map_pow]
private lemma pr_12 {K F : Type*} [Field K] [Field F] [Algebra K F] {g : F ≃ₐ[K] F}
    {ζ : K} {x : F} (hg : g x = ζ • x) : ∀ k : ℕ, (g ^ k) x = ζ ^ k • x
  | 0 => by simp only [pow_zero, AlgEquiv.one_apply, one_smul]
  | k + 1 => by
    rw [pow_succ', AlgEquiv.mul_apply, pr_12 hg k, map_smul, hg, smul_smul, pow_succ]
private lemma pr_03 {K F : Type*} [Field K] [Field F] [Algebra K F] {g : F ≃ₐ[K] F}
    {x : F} (hg : g x = x) : ∀ k : ℕ, (g ^ k) x = x
  | 0 => rfl
  | k + 1 => by rw [pow_succ', AlgEquiv.mul_apply, pr_03 hg k, hg]
private lemma x1a {G : Type*} [Monoid G] {p : ℕ} [NeZero p] {g : G} (hg : g ^ p = 1)
    (n : ℕ) : g ^ (n : ZMod p).val = g ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hg, one_pow, one_mul]
private lemma q20 {G : Type*} [Monoid G] {p : ℕ} [NeZero p] {g : G} (hg : g ^ p = 1)
    (a b : ZMod p) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ← x1a hg (_ + _), Nat.cast_add, a.natCast_zmod_val, b.natCast_zmod_val]
private lemma w05 {p : ℕ} [NeZero p] {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x : F} (hx : x ≠ 0) {a b : ZMod p}
    (h : ζ ^ a.val • x = ζ ^ b.val • x) : a = b := by
  rw [Algebra.smul_def, Algebra.smul_def] at h; rw [← a.natCast_zmod_val, ← b.natCast_zmod_val,
    hζ.pow_inj a.val_lt b.val_lt ((algebraMap K F).injective (mul_right_cancel₀ hx h))]
private lemma q0e {p : ℕ} [NeZero p] {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x : F} (hx : x ≠ 0) {a : ZMod p}
    (h : ζ ^ a.val • x = x) : a = 0 := w05 hζ hx (by
        simpa only [ZMod.val_zero, pow_zero, one_smul] using h)
private lemma q1d {p : ℕ} [NeZero p] {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x y : F} (hx : x ≠ 0) (h : y ^ p = x ^ p) :
    ∃ c : ZMod p, y = ζ ^ c.val • x :=
  let ⟨k, hk, he⟩ := (hζ.map_of_injective (algebraMap K F).injective).eq_pow_of_pow_eq_one
    (show (y * x⁻¹) ^ p = 1 by rw [mul_pow, h, inv_pow, mul_inv_cancel₀ (pow_ne_zero p hx)])
  ⟨k, by rw [ZMod.val_natCast_of_lt hk, Algebra.smul_def, map_pow, he, inv_mul_cancel_right₀ hx]⟩
private lemma x1d {p : ℕ} [NeZero p] {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x : F} (hx : x ≠ 0) {c : K}
    (hxp : x ^ p = algebraMap K F c) :
    ∃ χ : Additive (F ≃ₐ[K] F) →+ ZMod p, ∀ g, g x = ζ ^ (χ (.ofMul g)).val • x := by
  choose χ hχ using fun g : F ≃ₐ[K] F =>
    q1d hζ hx (by rw [← map_pow, hxp, g.commutes] : g x ^ p = x ^ p)
  exact ⟨AddMonoidHom.mk' (fun g => χ g.toMul) fun f g => w05 hζ hx <|
    (hχ (f.toMul * g.toMul)).symm.trans (by
      rw [AlgEquiv.mul_apply, hχ, map_smul, hχ, smul_smul, ← q20 hζ.pow_eq_one, add_comm]),
    hχ⟩
private lemma w0f {K F : Type*} [Field K] [Field F] [Algebra K F] {S : Set (F ≃ₐ[K] F)}
    {x : F} (h : ∀ g ∈ S, g x = x) : x ∈ fixedField (Subgroup.closure S) := fun ⟨_, hg⟩ =>
  Subgroup.closure_induction h rfl (fun f _ _ _ hf hg => (congrArg f hg).trans hf)
    (fun (f : F ≃ₐ[K] F) _ hf => f.injective ((f.apply_symm_apply x).trans hf.symm)) hg
private lemma x3a {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {S : Set Ω}
    {f g : adjoin K S ≃ₐ[K] adjoin K S}
    (h : ∀ x (hx : x ∈ S), f ⟨x, subset_adjoin K S hx⟩ = g ⟨x, subset_adjoin K S hx⟩) : f = g :=
  AlgEquiv.ext (AlgHom.congr_fun (adjoin_algHom_ext K (φ₁ := f.toAlgHom) (φ₂ := g.toAlgHom) h))
private lemma x1b {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {L E : IntermediateField K Ω} (hLE : L ≤ E) {g : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
    (h1 : ∀ x, g (inclusion hLE x) = inclusion hLE (σ x)) :
    ∀ j x, (g ^ j) (inclusion hLE x) = inclusion hLE ((σ ^ j) x)
  | 0, _ => rfl
  | j + 1, x => by
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, x1b hLE h1 j x, h1]
private lemma w20 {p : ℕ} (hp : p.Prime) {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {S T : Set Ω} [FiniteDimensional K (adjoin K S)] {β : adjoin K S}
    (hβ : ∀ y : adjoin K S, y ^ p ≠ β) {γ : Ω} (hγp : γ ^ p = (β : Ω)) (hT : T = S ∪ {γ}) :
    let L := adjoin K S; let E := adjoin K T
    ∃ (_ : FiniteDimensional K E), finrank K E = finrank K L * p ∧
      ∀ {hLE : L ≤ E} (ρ : L ≃ₐ[K] L) (c : E), (c : Ω) ^ p = (ρ β : Ω) →
        ∃ ρE : E ≃ₐ[K] E, (∀ s, ρE (inclusion hLE s) = inclusion hLE (ρ s)) ∧
          ρE ⟨γ, subset_adjoin K T (hT ▸ .inr rfl)⟩ = c := by
  intro L E; have hm := monic_X_pow_sub_C β hp.ne_zero
  have hr : aeval γ (X ^ p - C β : L[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hγp, sub_eq_zero]; rfl
  have hi : IsIntegral L γ := ⟨_, hm, hr⟩; have hmp := (minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime hp hβ) hr hm).symm
  let E' := adjoin L ({γ} : Set Ω)
  have hEr : E'.restrictScalars K = E := by rw [adjoin_adjoin_left, ← hT]
  have : FiniteDimensional L E' := adjoin.finiteDimensional hi
  have : FiniteDimensional K E' := Module.Finite.trans L E'
  have : FiniteDimensional K E := hEr ▸ (inferInstance : FiniteDimensional K E')
  have := Module.Free.of_divisionRing K L; have := Module.Free.of_divisionRing L E'
  have := Module.Free.of_divisionRing K E'; have := Module.Free.of_divisionRing K E
  refine ⟨‹_›, by rw [← hEr]; change finrank K E' = _
                  rw [← finrank_mul_finrank K L E', adjoin.finrank hi, hmp, natDegree_X_pow_sub_C],
    fun {hLE} ρ c hcp => ?_⟩
  let iL := (inclusion hLE).comp ρ.toAlgHom; let e1 := (adjoinRootEquivAdjoin L hi).symm
  have hev : eval₂ iL c (minpoly L γ) = 0 := by
    rw [hmp, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]; exact Subtype.ext (sub_eq_zero.mpr hcp)
  obtain ⟨φ, hφs, hφg⟩ : ∃ φ : E →ₐ[K] E, (∀ s, φ (inclusion hLE s) = iL s) ∧
      φ ⟨γ, subset_adjoin K T (hT ▸ .inr rfl)⟩ = c :=
    ⟨(AdjoinRoot.liftAlgHom _ iL c hev).comp
      ((e1.restrictScalars K).toAlgHom.comp (inclusion hEr.ge)),
     fun s => (congrArg _ (e1.commutes s)).trans (AdjoinRoot.liftAlgHom_of _ iL c hev s),
     (congrArg _ (adjoinRootEquivAdjoin_symm_apply_gen L hi)).trans
       (AdjoinRoot.liftAlgHom_root _ iL c hev)⟩
  exact ⟨AlgEquiv.ofBijective φ
    ⟨φ.injective, LinearMap.surjective_of_injective (f := φ.toLinearMap) φ.injective⟩, hφs, hφg⟩
private lemma q21 {p : ℕ} (hp : p.Prime) {K Ω : Type*} [Field K]
    [Field Ω] [Algebra K Ω] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a : K}
    (ha : ∀ y : K, y ^ p ≠ a) {w : Ω} (hw : w ^ p = algebraMap K Ω a) :
    let L := IntermediateField.adjoin K ({w} : Set Ω)
    Module.finrank K L = p ∧ Normal K L ∧
      ∃ σ : (L ≃ₐ[K] L), σ ⟨w, IntermediateField.mem_adjoin_simple_self K w⟩ =
        ⟨algebraMap K Ω ζ * w,
          mul_mem (L.algebraMap_mem ζ) (IntermediateField.mem_adjoin_simple_self K w)⟩ ∧
        ∀ k : ℕ, (σ ^ k) ⟨w, IntermediateField.mem_adjoin_simple_self K w⟩ =
          ⟨algebraMap K Ω (ζ ^ k) * w,
            mul_mem (L.algebraMap_mem (ζ ^ k)) (IntermediateField.mem_adjoin_simple_self K w)⟩ := by
  classical intro L; have hB : adjoin K (∅ : Set Ω) = ⊥ := adjoin_empty K Ω
  let eB := (botEquiv K Ω).toLinearEquiv
  have : FiniteDimensional K (adjoin K (∅ : Set Ω)) := hB.symm ▸ .equiv eB.symm
  obtain ⟨_, hd, hlift⟩ := w20 hp (S := ∅) (β := algebraMap K _ a) (fun y hy => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (by rw [← hB]; exact y.2 : (y : Ω) ∈ ⊥)
    exact ha c ((algebraMap K Ω).injective (by
      rw [map_pow, hc]; exact congrArg Subtype.val hy))) hw (Set.empty_union _).symm
  have hd' : finrank K L = p := hd.trans (by rw [hB, eB.finrank_eq, Module.finrank_self, one_mul])
  let wL : L := ⟨w, mem_adjoin_simple_self K w⟩; have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨σ, _, hσw⟩ := hlift (hLE := adjoin.mono K _ _ (Set.empty_subset _)) .refl (ζ • wL)
    (by change (ζ • w) ^ p = _; rw [w1c, hζ.pow_eq_one, one_smul, hw]; rfl)
  change σ wL = ζ • wL at hσw
  have hw0 := q2d hp.ne_zero (q11 hp.ne_zero ha) (Subtype.ext hw : wL ^ p = _)
  have hle : p ≤ Fintype.card (L ≃ₐ[K] L) := by
    simpa using Fintype.card_le_of_injective (fun j : ZMod p => σ ^ j.val) fun i j h =>
      w05 hζ hw0 (by simpa only [pr_12 hσw] using congrArg (· wL) h)
  exact ⟨hd', (IsGalois.of_card_aut_eq_finrank K L (Nat.card_eq_fintype_card.trans
    (((hd' ▸ AlgEquiv.card_le).antisymm hle).trans hd'.symm))).to_normal, σ,
    by rw [hσw, Algebra.smul_def]; rfl, fun k => by rw [pr_12 hσw, Algebra.smul_def]; rfl⟩
private lemma x04 {p : ℕ} [hp : Fact p.Prime] {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a : K} (ha : ∀ y : K, y ^ p ≠ a)
    {u : Ω} (hu : u ^ p = algebraMap K Ω a) :
    let L1 := adjoin K ({u} : Set Ω)
    finrank K L1 = p ∧ Normal K L1 ∧ ∃ σ1 : L1 ≃ₐ[K] L1,
      σ1 ⟨u, mem_adjoin_simple_self K u⟩ = ζ • ⟨u, mem_adjoin_simple_self K u⟩ ∧
      σ1 ^ p = 1 ∧ (∀ τ : L1 ≃ₐ[K] L1, ∃ j < p, σ1 ^ j = τ) ∧
      ∀ α : L1, algebraMap K L1 (Algebra.norm K α) = ∏ j ∈ range p, (σ1 ^ j) α := by
  classical intro L1; obtain ⟨hd, hn1, σ1, hσu', _⟩ := q21 hp.out hζ ha hu
  have : FiniteDimensional K L1 := finite_of_finrank_pos (hd ▸ hp.out.pos)
  have : IsGalois K L1 := IsGalois.mk; let u1 : L1 := ⟨u, mem_adjoin_simple_self K u⟩
  have hσu : σ1 u1 = ζ • u1 := hσu'.trans (Algebra.smul_def ζ u1).symm
  have hu1 := q2d hp.out.ne_zero (q11 hp.out.ne_zero ha)
    (Subtype.ext hu : u1 ^ p = algebraMap K L1 a)
  have hbij : Function.Bijective (fun j : Fin p => σ1 ^ j.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => Fin.ext <| hζ.pow_inj i.2 j.2 <|
      (algebraMap K L1).injective <| mul_right_cancel₀ hu1 (by
        have e := congrArg (· u1) h
        rwa [pr_12 hσu, pr_12 hσu, Algebra.smul_def, Algebra.smul_def] at e),
      by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]⟩
  refine ⟨hd, hn1, σ1, hσu, x3a fun _ hx => by
      rcases Set.mem_singleton_iff.mp hx with rfl
      change (σ1 ^ p) u1 = u1; rw [pr_12 hσu, hζ.pow_eq_one, one_smul],
    fun τ => let ⟨j, hj⟩ := hbij.2 τ; ⟨j.1, j.2, hj⟩, fun α => ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms, ← (Equiv.ofBijective _ hbij).prod_comp]
  exact Fin.prod_univ_eq_prod_range (fun j => (σ1 ^ j) α) p
private lemma x95 {p : ℕ} [NeZero p] {G : Type*} [Group G] {σ τ z : G}
    (hσ : σ ^ p = 1) (hτ : τ ^ p = 1) (hz : z ^ p = 1)
    (hzσ : Commute z σ) (hzτ : Commute z τ) (hτσ : τ * σ = σ * τ * z) :
    ∃ ϕ : HeisenbergFp p →* G, ∀ x, ϕ x = σ ^ x.2.1.val * τ ^ x.1.val * z ^ x.2.2.val := by
  have h1 n : τ * σ ^ n = σ ^ n * τ * z ^ n := by
    induction n with
    | zero => simp only [pow_zero, mul_one, one_mul]
    | succ n ih => rw [pow_succ σ, pow_succ' z, ← mul_assoc, ih, mul_assoc, (hzσ.pow_left n).eq,
        ← mul_assoc (σ ^ n * τ), mul_assoc (σ ^ n), hτσ]; simp only [mul_assoc]
  have hcp m n : τ ^ m * σ ^ n = σ ^ n * τ ^ m * z ^ (m * n) := by
    induction m with
    | zero => simp only [pow_zero, one_mul, mul_one, zero_mul]
    | succ m ih => rw [pow_succ τ, mul_assoc, h1, ← mul_assoc (τ ^ m), ← mul_assoc (τ ^ m), ih,
        mul_assoc (σ ^ n * τ ^ m), (hzτ.pow_left _).eq, add_mul, one_mul, pow_add]
                   simp only [mul_assoc]
  refine ⟨⟨⟨fun x => σ ^ x.2.1.val * τ ^ x.1.val * z ^ x.2.2.val, by
    simp only [show (1 : HeisenbergFp p) = (0, 0, 0) from rfl, ZMod.val_zero, pow_zero,
        mul_one]⟩, fun x y => ?_⟩, fun _ => rfl⟩
  let a2 := y.2.1.val; let b1 := x.1.val; let b2 := y.1.val; let c1 := x.2.2.val
  change σ ^ (x.2.1 + y.2.1).val * τ ^ (x.1 + y.1).val * z ^ (x.2.2 + y.2.2 + x.1 * y.2.1).val = _
  rw [q20 hσ, q20 hτ, add_comm (x.2.2 + y.2.2), q20 hz, q20 hz,
    show z ^ (x.1 * y.2.1).val = z ^ (b1 * a2) by
      rw [← x1a hz (b1 * a2), Nat.cast_mul, x.1.natCast_zmod_val, y.2.1.natCast_zmod_val]]
  simp only [mul_assoc]; congr 1
  rw [← mul_assoc (z ^ c1) (σ ^ a2), ((hzσ.pow_left _).pow_right _).eq, mul_assoc (σ ^ a2),
    ← mul_assoc (z ^ c1) (τ ^ b2), ((hzτ.pow_left _).pow_right _).eq, mul_assoc (τ ^ b2),
    ← mul_assoc (τ ^ b1) (σ ^ a2), hcp]; simp only [mul_assoc]
  rw [← mul_assoc (z ^ (b1 * a2)) (τ ^ b2), ((hzτ.pow_left _).pow_right _).eq, mul_assoc (τ ^ b2)]
private lemma x97 {p : ℕ} [hp : Fact p.Prime] {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : K}
    (ha : ∀ y : K, y ^ p ≠ a) (hba : ∀ (r : ℕ) (y : K), y ^ p ≠ a ^ r * b) {u w : Ω}
    (hu : u ^ p = algebraMap K Ω a) (hw : w ^ p = algebraMap K Ω b)
    (α : adjoin K ({u} : Set Ω)) (hα0 : α ≠ 0) (hnα : Algebra.norm K α = b) :
    let L12 := adjoin K ({u, w} : Set Ω)
    ∃ E : IntermediateField K Ω,
      L12 ≤ E ∧ FiniteDimensional K E ∧ Normal K E ∧ ∃ ψ : (E ≃ₐ[K] E) ≃* HeisenbergFp p, ∀ τ,
        (∀ x : E, (x : Ω) ∈ L12 → τ x = x) ↔ ψ τ ∈ heisenbergCenter p := by
  classical
  let L1 := adjoin K ({u} : Set Ω); have : NeZero p := ⟨hp.out.ne_zero⟩
  have hb0 := q11 hp.out.ne_zero fun y hy => hba 0 y (by rwa [pow_zero, one_mul])
  have hu0 := q2d hp.out.ne_zero (q11 hp.out.ne_zero ha) hu
  have hw0 := q2d hp.out.ne_zero hb0 hw
  obtain ⟨hd1, _, σ1, hσ1u, hσ1p, hσ1s, hnorm⟩ := x04 hζ ha hu
  have : FiniteDimensional K L1 := finite_of_finrank_pos (hd1 ▸ hp.out.pos)
  have : IsGalois K L1 := IsGalois.mk; let u1 : L1 := ⟨u, mem_adjoin_simple_self K u⟩
  have hb_np (y : L1) (hy : y ^ p = algebraMap K L1 b) : False := by
    obtain ⟨c, hc⟩ := q1d hζ (q2d hp.out.ne_zero hb0 hy)
      (by rw [← map_pow, hy, σ1.commutes] : σ1 y ^ p = y ^ p)
    let r := (-c).val; have hfix : σ1 (y * u1 ^ r) = y * u1 ^ r := by
      rw [map_mul, map_pow, hc, hσ1u, w1c, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← pow_add, ← x1a hζ.pow_eq_one, show ((c.val + r : ℕ) : ZMod p) = 0 by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel],
        ZMod.val_zero, pow_zero, one_smul]
    have hf : y * u1 ^ r ∈ (⊥ : IntermediateField K L1) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, fixingSubgroup_bot]
      exact fun ⟨τ, _⟩ => let ⟨j, _, hj⟩ := hσ1s τ; hj ▸ pr_03 hfix j
    obtain ⟨d, hd⟩ := mem_bot.mp hf; exact hba r d <| (algebraMap K L1).injective <| by
      rw [map_pow, hd, mul_pow, hy, ← pow_mul, mul_comm r, pow_mul,
        show u1 ^ p = algebraMap K L1 a from Subtype.ext hu, map_mul, map_pow, mul_comm]
  intro L12; obtain ⟨_, hd12, hlift12⟩ := w20 hp.out (S := {u}) hb_np hw
    Set.singleton_union.symm
  have hL1 : L1 ≤ L12 := adjoin.mono K _ _ (Set.singleton_subset_iff.mpr (.inl rfl))
  let i1 := inclusion hL1; let w12 : L12 := ⟨w, subset_adjoin K _ (.inr rfl)⟩
  obtain ⟨σ12, hσ12L, hσ12w⟩ := hlift12 (hLE := hL1) σ1 w12 (by rw [σ1.commutes]; exact hw)
  obtain ⟨τ12, hτ12L, hτ12w⟩ := hlift12 (hLE := hL1) .refl (ζ • w12) (by
    change (ζ • w) ^ p = _; rw [w1c, hζ.pow_eq_one, one_smul, hw]; rfl)
  change ∀ s, σ12 (i1 s) = i1 (σ1 s) at hσ12L; change ∀ s, τ12 (i1 s) = i1 s at hτ12L
  change σ12 w12 = w12 at hσ12w; change τ12 w12 = ζ • w12 at hτ12w
  have hc12 : σ12 * τ12 = τ12 * σ12 := x3a (by
    rintro _ (rfl | rfl)
    · change σ12 (τ12 (i1 u1)) = τ12 (σ12 (i1 u1)); rw [hτ12L, hσ12L, hτ12L]
    · change σ12 (τ12 w12) = τ12 (σ12 w12); rw [hσ12w, hτ12w, q10, hσ12w])
  obtain ⟨β, hβ0, hσβ⟩ : ∃ β : L1, β ≠ 0 ∧ σ1 β⁻¹ = β⁻¹ * algebraMap K L1 b * (α⁻¹) ^ p := by
    let β : L1 := ∏ j ∈ range p, (σ1 ^ j) α ^ j
    refine ⟨β, prod_ne_zero_iff.mpr fun j _ =>
      pow_ne_zero j ((map_ne_zero_iff _ (σ1 ^ j).injective).mpr hα0), ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    have hmul : σ1 β * algebraMap K L1 b = β * α ^ p := by
      rw [← hnα, hnorm α]; simp only [β, map_prod, map_pow, ← AlgEquiv.mul_apply, ← pow_succ']
      rw [hm, prod_range_succ, (hm ▸ hσ1p : σ1 ^ m.succ = 1), AlgEquiv.one_apply,
        prod_range_succ' (fun j => (σ1 ^ j) α), prod_range_succ' (fun j => (σ1 ^ j) α ^ j)]
      simp only [pow_zero, AlgEquiv.one_apply, mul_one]
      rw [mul_mul_mul_comm, ← prod_mul_distrib]; simp only [← pow_succ]
    have : algebraMap K L1 b ≠ 0 := (map_ne_zero_iff _ (algebraMap K L1).injective).mpr hb0
    rw [map_inv₀, show σ1 β = β * (algebraMap K L1 b)⁻¹ * α ^ p from
      mul_right_cancel₀ this (hmul.trans (by rw [mul_right_comm, inv_mul_cancel_right₀ this])),
      mul_inv, mul_inv, inv_inv, inv_pow]
  obtain ⟨γ, hγp⟩ := IsAlgClosed.exists_pow_nat_eq (i1 β⁻¹ : Ω) hp.out.pos
  have hb0' : (i1 β⁻¹ : Ω) ≠ 0 := fun h => inv_ne_zero hβ0 (Subtype.ext h)
  have hγ0 : γ ≠ 0 := fun h => hb0' (hγp ▸ h.symm ▸ zero_pow hp.out.ne_zero)
  have hβ_np (y : L12) (hy : y ^ p = i1 β⁻¹) : False := by
    have hy0 : y ≠ 0 := fun h => hb0' (by rw [← hy, h]; exact zero_pow hp.out.ne_zero)
    have hb1 : y * w12 * (i1 α)⁻¹ ≠ 0 := mul_ne_zero
      (mul_ne_zero hy0 fun h => hw0 (congrArg Subtype.val h))
      (inv_ne_zero ((map_ne_zero_iff i1 i1.injective).mpr hα0))
    obtain ⟨r, hr⟩ := q1d hζ hb1 (show σ12 y ^ p = _ by
      rw [← map_pow, hy, hσ12L, hσβ, map_mul, map_mul, ← hy, map_pow, map_inv₀, mul_pow, mul_pow,
        show w12 ^ p = i1 (algebraMap K L1 b) from Subtype.ext hw])
    obtain ⟨t, ht⟩ := q1d hζ hy0 (by rw [← map_pow, hy, hτ12L] : τ12 y ^ p = y ^ p)
    have hne : σ12 (τ12 y) ≠ 0 := by
      rw [ht, q10, hr, smul_smul, ← pow_add]
      exact smul_ne_zero (pow_ne_zero _ (hζ.ne_zero hp.out.ne_zero)) hb1
    have he : σ12 (τ12 y) = algebraMap K L12 ζ * σ12 (τ12 y) := (AlgEquiv.ext_iff.mp hc12 y).trans
      (by rw [← Algebra.smul_def]; change τ12 (σ12 y) = ζ • σ12 (τ12 y)
          simp only [hr, ht, q10, map_mul, map_inv₀, hτ12w, hτ12L, smul_mul_assoc,
            mul_smul_comm, smul_smul]; congr 1; ring)
    exact hζ.ne_one hp.out.one_lt ((algebraMap K L12).injective
      (mul_right_cancel₀ hne (he.symm.trans (by rw [map_one, one_mul]))))
  obtain ⟨hEf, hdE, hliftE⟩ := w20 hp.out hβ_np hγp Set.union_singleton.symm
  let E := adjoin K (insert γ {u, w} : Set Ω)
  have hLE : L12 ≤ E := adjoin.mono K _ _ (Set.subset_insert _ _)
  let i2 := inclusion hLE; let γE : E := ⟨γ, subset_adjoin K _ (.inl rfl)⟩
  let uE := i2 (i1 u1); let wE := i2 w12
  have hEd : finrank K E = p ^ 3 := by rw [hdE, hd12, hd1, pow_succ, pow_succ, pow_one]
  obtain ⟨σE, hσE, hσγ⟩ := hliftE (hLE := hLE) σ12 (γE * wE * (i2 (i1 α))⁻¹) (by
    change (γ * w * (α : Ω)⁻¹) ^ p = _; rw [hσ12L, mul_pow, mul_pow, hγp, hw]
    exact (congrArg Subtype.val hσβ).symm)
  obtain ⟨τE, hτE, hτγ⟩ := hliftE (hLE := hLE) τ12 γE (by rw [hτ12L]; exact hγp)
  obtain ⟨zE, hzE, hzγ⟩ := hliftE (hLE := hLE) .refl (ζ • γE) (by
    change (ζ • γ) ^ p = _; rw [w1c, hζ.pow_eq_one, one_smul, hγp]; rfl)
  change ∀ s, σE (i2 s) = i2 (σ12 s) at hσE; change ∀ s, τE (i2 s) = i2 (τ12 s) at hτE
  change ∀ s, zE (i2 s) = i2 s at hzE
  change σE γE = _ at hσγ; change τE γE = _ at hτγ; change zE γE = _ at hzγ
  have hext {f g : E ≃ₐ[K] E} (h1 : f uE = g uE) (h2 : f wE = g wE) (h3 : f γE = g γE) : f = g :=
    x3a (by rintro _ (rfl | rfl | rfl); exacts [h3, h1, h2])
  have hσu : σE uE = ζ • uE := by rw [hσE, hσ12L, hσ1u, q10, q10]
  have hσw : σE wE = wE := by rw [hσE, hσ12w]
  have hτu : τE uE = uE := by rw [hτE, hτ12L]
  have hτw : τE wE = ζ • wE := by rw [hτE, hτ12w, q10]
  have hzu : zE uE = uE := hzE _; have hzw : zE wE = wE := hzE _
  have hsp {g : E ≃ₐ[K] E} {x} (h : g x = ζ • x) : (g ^ p) x = x := by
    rw [pr_12 h p, hζ.pow_eq_one, one_smul]
  have h2 (f g : E ≃ₐ[K] E) (x) : (f * g) x = f (g x) := rfl
  have hzσ : Commute zE σE := hext (by simp only [h2, hσu, hzu, q10])
    (by simp only [h2, hσw, hzw])
    (by simp only [h2, hσγ, hzγ, hzw, hzE, q10, map_mul, map_inv₀, smul_mul_assoc])
  have hzτ : Commute zE τE := hext (by simp only [h2, hτu, hzu])
    (by simp only [h2, hτw, hzw, q10]) (by simp only [h2, hτγ, hzγ, q10])
  have hτσ : τE * σE = σE * τE * zE := hext (by simp only [h2, hσu, hτu, hzu, q10])
    (by simp only [h2, hσw, hτw, hzw, q10]) (by
      simp only [h2, hσγ, hzγ, hτγ, hτw, hτE, hτ12L, q10, map_mul, map_inv₀, mul_smul_comm,
        smul_mul_assoc])
  have hzp : zE ^ p = 1 := hext (pr_03 hzu p) (pr_03 hzw p) (hsp hzγ)
  have hτp : τE ^ p = 1 := hext (pr_03 hτu p) (hsp hτw) (pr_03 hτγ p)
  have hσp : σE ^ p = 1 := hext (hsp hσu) (pr_03 hσw p) <| by
    have hk k : (σE ^ k) γE = γE * wE ^ k * (∏ j ∈ range k, (σE ^ j) (i2 (i1 α)))⁻¹ := by
        induction k with
        | zero => change γE = _; rw [pow_zero, prod_range_zero, inv_one, mul_one, mul_one]
        | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hσγ, map_mul, map_mul, map_inv₀,
            pr_03 hσw, ih, prod_range_succ, pow_succ, mul_inv_rev]; ring
    have hL j : (σE ^ j) (i2 (i1 α)) = i2 (i1 ((σ1 ^ j) α)) :=
      (x1b hLE hσE j _).trans (congrArg i2 (x1b hL1 hσ12L j α))
    change (σE ^ p) γE = γE; rw [hk p, show ∏ j ∈ range p, (σE ^ j) (i2 (i1 α)) = wE ^ p by
      simp_rw [hL, ← map_prod, ← hnorm, hnα]; exact Subtype.ext hw.symm,
      mul_inv_cancel_right₀ (pow_ne_zero p fun h => hw0 (congrArg Subtype.val h))]
  obtain ⟨ϕ, hϕ⟩ := x95 hσp hτp hzp hzσ hzτ hτσ
  have hact x : ϕ x uE = ζ ^ x.2.1.val • uE ∧ ϕ x wE = ζ ^ x.1.val • wE :=
    ⟨by simp only [hϕ, h2, pr_03 hzu, pr_03 hτu, pr_12 hσu],
     by simp only [hϕ, h2, pr_03 hzw, pr_12 hτw, q10, pr_03 hσw]⟩
  have huE : uE ≠ 0 := (hu0 <| congrArg (·.1) ·); have hwE : wE ≠ 0 := (hw0 <| congrArg (·.1) ·)
  have hinj : Function.Injective ϕ := fun x y h => eq_of_mul_inv_eq_one <| by
    set d := x * y⁻¹; have h1 : ϕ d = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨hu1, hw1⟩ := hact d; rw [h1, AlgEquiv.one_apply] at hu1 hw1
    have hd1 := q0e hζ hwE hw1.symm; have hd2 := q0e hζ huE hu1.symm
    exact pr_00 hd1 hd2 (q0e hζ (fun h0 => hγ0 (congrArg Subtype.val h0))
      ((pr_12 hzγ _).symm.trans (by
        simpa only [hϕ, hd1, hd2, ZMod.val_zero, pow_zero, mul_one, one_mul, AlgEquiv.one_apply]
          using congrArg (· γE) h1)))
  let _ : Fintype (HeisenbergFp p) := inferInstanceAs (Fintype (ZMod p × ZMod p × ZMod p))
  have hc := Nat.card_eq_fintype_card.symm.trans (pr_06 p)
  have hce := (Fintype.card_le_of_injective ϕ hinj).antisymm (hc ▸ hEd ▸ AlgEquiv.card_le)
  have := Module.Free.of_divisionRing K E
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (E ≃ₐ[K] E) ≃* HeisenbergFp p, ∀ x, ψ.symm x = ϕ x :=
    ⟨(MulEquiv.ofBijective ϕ
      ((Fintype.bijective_iff_injective_and_card ϕ).mpr ⟨hinj, hce⟩)).symm, fun _ => rfl⟩
  refine ⟨E, hLE, hEf, (IsGalois.of_card_aut_eq_finrank K E
    (by rw [Nat.card_eq_fintype_card, ← hce, hc, hEd])).to_normal, ψ, fun τ => ?_⟩
  obtain ⟨x, rfl⟩ := ψ.symm.surjective τ; rw [ψ.apply_symm_apply, hψ]
  exact ⟨fun hf => ⟨q0e hζ hwE ((hact x).2.symm.trans (hf wE w12.2)),
      q0e hζ huE ((hact x).1.symm.trans (hf uE (i1 u1).2))⟩, fun ⟨h1, h2⟩ s hs => by
      simp only [hϕ, h1, h2, ZMod.val_zero, pow_zero, mul_one, one_mul]
      exact pr_03 (hzE ⟨s.1, hs⟩) _⟩

private lemma x96 {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) {K Ω : Type*} [Field K]
    [CharZero K] [Field Ω] [Algebra K Ω] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : K}
    (ha : ∀ y : K, y ^ p ≠ a) (hba : ∀ (r : ℕ) (y : K), y ^ p ≠ a ^ r * b) {u w : Ω}
    (hu : u ^ p = algebraMap K Ω a) (hw : w ^ p = algebraMap K Ω b)
    (E : IntermediateField K Ω) (hLE : adjoin K ({u, w} : Set Ω) ≤ E)
    [FiniteDimensional K E] [Normal K E] (ψ : (E ≃ₐ[K] E) ≃* HeisenbergFp p)
    (hψc : ∀ τ : E ≃ₐ[K] E,
      (∀ x : E, (x : Ω) ∈ adjoin K ({u, w} : Set Ω) → τ x = x) ↔ ψ τ ∈ heisenbergCenter p) :
    ∃ α : adjoin K ({u} : Set Ω), α ≠ 0 ∧ Algebra.norm K α = b := by
  classical
  have hb0 := q11 hp.out.ne_zero fun y hy => hba 0 y (by rwa [pow_zero, one_mul])
  let L1 := adjoin K ({u} : Set Ω)
  have : NeZero p := ⟨hp.out.ne_zero⟩; have : IsGalois K E := IsGalois.mk
  obtain ⟨hd1, _, σ1, hσ1u, _, _, hnorm⟩ := x04 hζ ha hu
  have hu12 := subset_adjoin K ({u, w} : Set Ω) (.inl rfl)
  have hw12 := subset_adjoin K ({u, w} : Set Ω) (.inr rfl)
  let uE : E := ⟨u, hLE hu12⟩; let wE : E := ⟨w, hLE hw12⟩
  have hu0 := q2d hp.out.ne_zero (q11 hp.out.ne_zero ha)
    (Subtype.ext hu : uE ^ p = _)
  have hw0 := q2d hp.out.ne_zero hb0 (Subtype.ext hw : wE ^ p = _)
  obtain ⟨χu, hχu⟩ := x1d hζ hu0 (Subtype.ext hu : uE ^ p = _)
  obtain ⟨χw, hχw⟩ := x1d hζ hw0 (Subtype.ext hw : wE ^ p = _)
  let φ := AddMonoidHom.prod χu χw; let mkH (r s t : ZMod p) : HeisenbergFp p := (r, s, t)
  have hsc t : ψ (ψ.symm (mkH 0 0 t)) ∈ heisenbergCenter p := by
    rw [ψ.apply_symm_apply]; exact ⟨rfl, rfl⟩
  have hker g : φ (.ofMul g) = 0 ↔ ψ g ∈ heisenbergCenter p := (Prod.ext_iff.trans
    ⟨fun ⟨h1, h2⟩ x hx => by
      obtain ⟨y, hy, e⟩ := (show adjoin K ({u, w} : Set Ω) ≤
          (fixedField (closure ({g} : Set _))).map E.val from adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        exacts [⟨uE, w0f (by rintro _ h; rw [Set.mem_singleton_iff.mp h, hχu g,
            show χu _ = 0 from h1, ZMod.val_zero, pow_zero, one_smul]), rfl⟩,
          ⟨wE, w0f (by rintro _ h; rw [Set.mem_singleton_iff.mp h, hχw g,
            show χw _ = 0 from h2, ZMod.val_zero, pow_zero, one_smul]), rfl⟩])) hx
      exact Subtype.ext e ▸ hy ⟨g, subset_closure rfl⟩,
     fun hf => ⟨q0e hζ hu0 ((hχu g).symm.trans (hf uE hu12)),
       q0e hζ hw0 ((hχw g).symm.trans (hf wE hw12))⟩⟩).trans (hψc g)
  let lin := (AddMonoidHom.mk' (fun x : ZMod p × ZMod p => φ (.ofMul (ψ.symm (mkH x.1 x.2 0))))
    fun x y => by
      rw [show mkH (x + y).1 (x + y).2 0 = mkH x.1 x.2 0 * mkH y.1 y.2 0 * mkH 0 0 (-(x.1 * y.2))
          from pr_00 (add_zero _).symm (add_zero _).symm
            (by change (0 : ZMod p) = 0 + 0 + _ + -_ + _ * 0; ring), ψ.symm.map_mul,
        ψ.symm.map_mul, ofMul_mul, ofMul_mul, map_add, map_add,
        (hker (ψ.symm (mkH 0 0 _))).mpr (hsc _), add_zero]).toZModLinearMap p
  have hls : Function.Surjective lin := _root_.Finite.injective_iff_surjective.mp fun x y h => by
    have hc := (hker _).mp (show lin (x - y) = 0 by rw [map_sub, h, sub_self])
    rw [ψ.apply_symm_apply] at hc; exact sub_eq_zero.mp (Prod.ext hc.1 hc.2)
  obtain ⟨⟨a1, b1⟩, hv1⟩ := hls (1, 0); obtain ⟨⟨a2, b2⟩, hv2⟩ := hls (0, 1)
  let δ := a1 * b2 - b1 * a2; have hδ : δ ≠ 0 := fun hd => zero_ne_one (α := ZMod p) <| by
    have h0 (r s) (e1 : r * a1 = s * a2) (e2 : r * b1 = s * b2) : r = 0 := by
      have := congrArg lin (Prod.ext e1 e2 : r • (a1, b1) = s • (a2, b2))
      rw [map_smul, map_smul, hv1, hv2] at this; simpa only [smul_eq_mul, mul_one, mul_zero]
          using (Prod.mk.inj this).1
    have hd' := sub_eq_zero.mp hd
    rw [show (a2, b2) = 0 from Prod.ext (h0 a2 a1 (mul_comm _ _) (by rw [mul_comm a2, hd'.symm]))
      (h0 b2 b1 (by rw [mul_comm b2, hd']) (mul_comm _ _)), map_zero] at hv2
    exact (Prod.mk.inj hv2).2
  let sh := ψ.symm (mkH a1 b1 0); let th := ψ.symm (mkH a2 b2 0); let zh := ψ.symm (mkH 0 0 δ)
  have hexp (g : E ≃ₐ[K] E) : g ^ p = 1 :=
    ψ.injective (by rw [map_pow, map_one, hFp_p p hodd])
  have hzc' (g) : Commute zh g := ψ.injective <| by
    simpa only [map_mul] using (mem_center_iff.mp (pr_07 p (hsc δ)) (ψ g)).symm
  have hst : sh * th = th * sh * zh := ψ.injective <| by
    simp only [sh, th, zh, map_mul, ψ.apply_symm_apply]
    have h1 (x y : ZMod p) : x + y = y + x + 0 := by ring
    exact pr_00 (h1 _ _) (h1 _ _) (by change (0 : ZMod p) + 0 + _ = 0 + 0 + _ + δ + _; ring)
  have hzf := (hψc zh).mpr (hsc δ); obtain ⟨hv1u : χu _ = 1, hv1w : χw _ = 0⟩ := Prod.mk.inj hv1
  obtain ⟨hv2u : χu _ = 0, hv2w : χw _ = 1⟩ := Prod.mk.inj hv2
  have hsu : sh uE = ζ • uE := by rw [hχu, hv1u, ZMod.val_one p, pow_one]
  have hsw : sh wE = wE := by rw [hχw, hv1w, ZMod.val_zero, pow_zero, one_smul]
  have htu : th uE = uE := by rw [hχu, hv2u, ZMod.val_zero, pow_zero, one_smul]
  have htw : th wE = ζ • wE := by rw [hχw, hv2w, ZMod.val_one p, pow_one]
  let Ft := fixedField (zpowers th); have hnot : ¬ ∀ y : Ft, zh y.1 = y.1 := fun hall => by
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp
      (by rw [← fixingSubgroup_fixedField (zpowers th)]; exact fun y => hall y : zh ∈ _)
    have h0 : χw (.ofMul (th ^ n)) = 0 := (Prod.mk.inj (hn ▸ (hker zh).mpr (hsc δ))).2
    rw [ofMul_zpow, map_zsmul, hv2w, zsmul_one] at h0
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0
    rw [zpow_mul, zpow_natCast, hexp th, one_zpow] at hn
    exact hδ (congrArg (·.2.2) ((ψ.apply_symm_apply (0, 0, δ)).symm.trans
      (by change ψ zh = 1; rw [← hn, map_one])))
  let ch (j : ZMod p) : Ft →* E := (zh ^ j.val).toMonoidHom.comp Ft.val.toMonoidHom
  have hci : Function.Injective ch := fun i j h => by_contra fun hne => hnot fun y => by
    have hd : (zh ^ (i - j).val) y.1 = y.1 := (zh ^ j.val).injective <| by
      rw [← AlgEquiv.mul_apply, ← q20 (hexp zh), add_sub_cancel]
      exact DFunLike.congr_fun h y
    have hf := pr_03 hd (i - j)⁻¹.val
    rwa [← pow_mul, ← x1a (hexp zh), Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, mul_inv_cancel₀ (sub_ne_zero.mpr hne), ZMod.val_one p, pow_one] at hf
  obtain ⟨y, hγ0⟩ : ∃ y : Ft, ∑ j : ZMod p, (ζ⁻¹ ^ j.val) • (zh ^ j.val) y.1 ≠ 0 :=
    by_contra fun ha => one_ne_zero (α := E) <| by
      simpa using Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom Ft E).comp ch hci)
        (fun j => algebraMap K E (ζ⁻¹ ^ j.val))
        (funext fun y => by_contra fun h => ha ⟨y, by simpa [ch, Algebra.smul_def] using h⟩) 0
  set γ : E := ∑ j : ZMod p, (ζ⁻¹ ^ j.val) • (zh ^ j.val) y.1; have hγt : th γ = γ := by
    simp only [γ, map_sum, q10]; refine sum_congr rfl fun j _ => congrArg _ ?_
    rw [← AlgEquiv.mul_apply, ((hzc' th).symm.pow_right _).eq]
    exact congrArg _ (y.2 ⟨th, mem_zpowers th⟩)
  have hζ0 := hζ.ne_zero hp.out.ne_zero; have hγz : zh γ = ζ • γ := by
    simp only [γ, map_sum, q10, smul_sum, ← AlgEquiv.mul_apply, ← pow_succ']
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun j => by
      simp only [Equiv.coe_addRight, q20 (hexp zh), q20 hζ.inv.pow_eq_one, pow_one,
        ZMod.val_one p, pow_succ zh j.val, smul_smul, mul_left_comm ζ, mul_inv_cancel₀ hζ0, mul_one]
  have hts : th (sh γ) = ζ⁻¹ • sh γ := by
    rw [← inv_smul_smul₀ hζ0 (th (sh γ)), ← q10 th, ← q10 sh, ← hγz, ← AlgEquiv.mul_apply,
      ← AlgEquiv.mul_apply, ← hst, AlgEquiv.mul_apply, hγt]
  let q0 := sh γ * γ⁻¹ * wE; have hqt : th q0 = q0 := by
    simp only [q0, map_mul, map_inv₀, hts, hγt, htw, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hζ0, one_smul]
  have hqz : zh q0 = q0 := by
    have hzs : zh (sh γ) = ζ • sh γ := by
      rw [← AlgEquiv.mul_apply, (hzc' sh).eq, AlgEquiv.mul_apply, hγz, q10]
    have h0 : algebraMap K E ζ ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).mpr hζ0
    simp only [q0, map_mul, map_inv₀, hzs, hγz, hzf wE hw12, Algebra.smul_def, mul_inv_rev]
    rw [mul_comm γ⁻¹, ← mul_assoc (_ * _), mul_right_comm _ (sh γ), mul_inv_cancel₀ h0, one_mul]
  let Htz := Subgroup.closure ({th, zh} : Set _); let Ftz := fixedField Htz
  have hH : p ^ 2 ≤ Nat.card Htz := by
    simpa only [Nat.card_prod, Nat.card_zmod, sq] using Nat.card_le_card_of_injective
      (fun x : ZMod p × ZMod p => (⟨th ^ x.1.val * zh ^ x.2.val, mul_mem
        (pow_mem (subset_closure (.inl rfl)) _) (pow_mem (subset_closure (.inr rfl)) _)⟩ : Htz))
      fun x y h => by
        have he : th ^ x.1.val * zh ^ x.2.val = _ := congrArg Subtype.val h
        have h1 := w05 hζ hw0 (by
          simpa only [AlgEquiv.mul_apply, pr_03 (hzf wE hw12), pr_12 htw]
            using congrArg (· wE) he)
        rw [h1] at he; exact Prod.ext h1 (w05 hζ hγ0
          (by simpa only [pr_12 hγz] using congrArg (· γ) (mul_left_cancel he)))
  have := Module.Free.of_divisionRing K Ftz; have := Module.Free.of_divisionRing Ftz E
  have htwr := finrank_mul_finrank K Ftz E
  rw [finrank_fixedField_eq_card Htz, ← IsGalois.card_aut_eq_finrank K E, Nat.card_congr ψ.toEquiv,
    pr_06 p] at htwr
  let eF := (equivMap Ftz E.val).toLinearEquiv
  have : FiniteDimensional K (Ftz.map E.val) := .equiv eF
  have hL1e : L1 = Ftz.map E.val := eq_of_le_of_finrank_le (adjoin_le_iff.mpr <|
    Set.singleton_subset_iff.mpr ⟨uE, w0f (by
      rintro _ (rfl | rfl); exacts [htu, hzf uE hu12]), rfl⟩)
    (by rw [hd1, eF.symm.finrank_eq]; exact Nat.le_of_mul_le_mul_right
          ((Nat.mul_le_mul_left _ hH).trans_eq (htwr.trans (pow_succ' p 2))) (pow_pos hp.out.pos 2))
  let α : L1 := ⟨q0, hL1e ▸ ⟨q0, w0f (by rintro _ (rfl | rfl); exacts [hqt, hqz]), rfl⟩⟩
  have hL1E : L1 ≤ E := (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hu12)).trans hLE
  have hshj := x1b hL1E (g := sh) (σ := σ1) (AlgHom.congr_fun <| adjoin_algHom_ext K
    (φ₁ := sh.toAlgHom.comp (inclusion hL1E)) (φ₂ := (inclusion hL1E).comp σ1.toAlgHom) fun _ ht =>
      by rcases Set.mem_singleton_iff.mp ht with rfl
         exact hsu.trans ((q10 (inclusion hL1E) ζ _).symm.trans (congrArg _ hσ1u.symm)))
  have htel n : γ * ∏ j ∈ range n, (sh ^ j) q0 = (sh ^ n) γ * wE ^ n := by
    induction n with
    | zero => rw [prod_range_zero, mul_one, pow_zero, pow_zero, AlgEquiv.one_apply, mul_one]
    | succ n ih =>
      rw [prod_range_succ, ← mul_assoc, ih, mul_right_comm, ← map_mul, show γ * q0 = sh γ * wE by
          dsimp only [q0]; rw [← mul_assoc, ← mul_assoc, mul_comm γ (sh γ),
            mul_inv_cancel_right₀ hγ0], map_mul, pr_03 hsw, ← AlgEquiv.mul_apply, ← pow_succ,
        pow_succ wE]; ring
  have hq0 : q0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero_iff sh sh.injective).mpr hγ0) (inv_ne_zero hγ0)) hw0
  refine ⟨α, fun h => hq0 (Subtype.ext (congrArg Subtype.val h : (q0 : Ω) = 0)),
    (algebraMap K E).injective ?_⟩
  rw [← (inclusion hL1E).commutes, hnorm α, map_prod, prod_congr rfl fun j _ => (hshj j α).symm]
  exact mul_left_cancel₀ hγ0 ((htel p).trans
    (by rw [hexp sh, AlgEquiv.one_apply]; exact congrArg _ (Subtype.ext hw)))

/-- `K(u, w)` embeds centrally in a `HeisenbergFp p` Galois extension iff `b` is a `K(u)ˣ`-norm. -/
theorem heisenberg_kummer_iff_isNorm (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : K}
    (ha : ∀ y : K, y ^ p ≠ a)
    (hba : ∀ (r : ℕ) (y : K), y ^ p ≠ a ^ r * b)
    {u w : AlgebraicClosure K} (hu : u ^ p = algebraMap K (AlgebraicClosure K) a)
    (hw : w ^ p = algebraMap K (AlgebraicClosure K) b) :
    (let L12 := IntermediateField.adjoin K ({u, w} : Set (AlgebraicClosure K))
     ∃ E : IntermediateField K (AlgebraicClosure K), L12 ≤ E ∧ FiniteDimensional K E ∧ Normal K E ∧
       ∃ ψ : (E ≃ₐ[K] E) ≃* HeisenbergFp p, ∀ τ : (E ≃ₐ[K] E),
           (∀ x : E, (x : AlgebraicClosure K) ∈ L12 → τ x = x) ↔ ψ τ ∈ heisenbergCenter p) ↔
    (∃ α : IntermediateField.adjoin K ({u} : Set (AlgebraicClosure K)),
      α ≠ 0 ∧ Algebra.norm K α = b) :=
  ⟨fun ⟨E, hLE, _, _, ψ, hψc⟩ => x96 hodd hζ ha hba hu hw E hLE ψ hψc,
   fun ⟨α, hα0, hnα⟩ => x97 hζ ha hba hu hw α hα0 hnα⟩

end HeisenbergKummer

section CyclotomicUnitNorms

open Polynomial Finset
private lemma q13 (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    (p : ℤ_[p]) ^ k ∣ a ↔ ‖a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
private lemma x25 {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} :
    PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
private lemma x8b {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (h : ¬(p : ℤ_[p]) ∣ a) : IsUnit a :=
  PadicInt.isUnit_iff.mpr ((PadicInt.norm_le_one a).antisymm
    (not_lt.mp ((PadicInt.norm_lt_one_iff_dvd a).not.mpr h)))
private lemma x76 {p : ℕ} [Fact p.Prime] : ¬(p : ℤ_[p]) ∣ 1 := fun h =>
  one_ne_zero (α := ZMod p) (by simpa only [one_ne_zero, map_one] using x25.mpr h)
private lemma q0d {R : Type*} [CommRing R] {π x : R} :
    Ideal.Quotient.mk (Ideal.span {π}) x = 0 ↔ π ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
private lemma s2_pmod {M : Type*} [Monoid M] {x : M} {p : ℕ} (h : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, h, one_pow, one_mul]
private lemma x43 {M : Type*} [CommMonoid M] {p : ℕ} [NeZero p] (f : ℕ → M) :
    ∏ j : ZMod p, f j.val = ∏ j : Fin p, f j.1 :=
  (Fintype.prod_equiv ⟨fun j : Fin p => (j.1 : ZMod p), fun z => ⟨z.val, z.val_lt⟩,
    fun j => Fin.ext (ZMod.val_natCast_of_lt j.2), ZMod.natCast_zmod_val⟩ _ _
    fun j => congrArg f (ZMod.val_natCast_of_lt j.2).symm).symm
private lemma x38 {S : Type*} [CommRing S] {T : Subring S} {x : T} {n : ℕ}
    (h : IsPrimitiveRoot (x : S) n) : IsPrimitiveRoot x n :=
  (IsPrimitiveRoot.iff_def x n).mpr
    ⟨Subtype.ext h.pow_eq_one, fun l e => h.dvd_of_pow_eq_one l (congrArg (·.1) e)⟩
private lemma x9f {K : Type*} [Field K] [DecidableEq K] {n : ℕ} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) : nthRootsFinset n (1 : K) = (range n).image (ζ ^ ·) := by
  have : NeZero n := ⟨hn.ne'⟩; ext; simpa [mem_nthRootsFinset hn] using ⟨hζ.eq_pow_of_pow_eq_one,
    fun ⟨_, _, e⟩ => by rw [← e, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩
private lemma x8d {R : Type*} [CommRing R] (y : R) : ∀ k : ℕ, y ^ 2 ∣ (1 + y) ^ k - (1 + k * y)
  | 0 => by simp
  | k + 1 => by
    convert dvd_add (dvd_mul_of_dvd_right (x8d y k) (1 + y)) (dvd_mul_left _ (k : R)) using 1
    push_cast; ring
private lemma x8c {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) {R : Type*} [CommRing R] (y : R) :
    (p : R) * y ^ 2 ∣ (1 + y) ^ p - (1 + p * y + y ^ p) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 :=
    ⟨p - 3, by obtain ⟨_, rfl⟩ := hodd; have := hp.out.two_le; omega⟩
  rw [add_comm (1 : R), add_pow, sum_range_succ, sum_range_succ', sum_range_succ']
  simp only [one_pow, mul_one, zero_add, pow_zero, pow_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one]
  have hd : ((m + 3 : ℕ) : R) * y ^ 2 ∣
      ∑ i ∈ range (m + 1), y ^ (i + 2) * ((m + 3).choose (i + 2) : R) :=
    dvd_sum fun i hi => by
      obtain ⟨q, e⟩ := hp.out.dvd_choose_self (i + 1).succ_ne_zero
        (by have := mem_range.mp hi; omega)
      exact ⟨y ^ i * q, by rw [pow_add, show i + 2 = (i + 1).succ from rfl, e, Nat.cast_mul]; ring⟩
  convert hd using 1; ring
private lemma x9e {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (z : ℤ_[p]) : IsUnit (1 + (p : ℤ_[p]) ^ k * z) :=
  have _ := hp; x8b fun h => x76 <| by
    simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega
      : k ≠ 0)) z)
private lemma s2_lim {p : ℕ} [hp : Fact p.Prime] (seq : ℕ → ℤ_[p])
    (hstep : ∀ n, (p : ℤ_[p]) ^ (n + 1) ∣ (seq (n + 1) - seq n)) :
    ∃ w : ℤ_[p], Filter.Tendsto seq Filter.atTop (nhds w) :=
  cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (↑p)⁻¹ (↑p)⁻¹
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)) fun n => by
      rw [dist_comm, dist_eq_norm, ← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg]
      exact (q13 p _ _).mp (hstep n)
private lemma x98 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {k : ℕ} (hk : 1 ≤ k) (r : ℕ) {R : Type*} [CommRing R] (z : R) :
    (p : R) ^ (k + r + 1) ∣ ((1 + (p : R) ^ k * z) ^ (p ^ r) - (1 + (p : R) ^ (k + r) * z)) := by
  have : 3 ≤ p := by obtain ⟨_, rfl⟩ := hodd; have := hp.out.two_le; omega
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih; let j := k + r; let y : R := p ^ j * (z + p * c)
    rw [pow_succ p r, pow_mul, eq_add_of_sub_eq hc, ← add_assoc, show (p : R) ^ (j + 1) * c +
      (1 + p ^ j * z) = 1 + y by simp only [y, pow_succ]; ring]
    convert dvd_add (dvd_add ((show (p : R) ^ (j + 2) ∣ p * y ^ 2 by
        rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_succ']
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _).trans (x8c hodd y))
      (by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by dsimp [j]; nlinarith)) _ : _ ∣ y ^ p))
      (dvd_mul_right _ c) using 1; simp only [y, j, pow_succ]; ring
private lemma s2_tot {p m k : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hm : 1 ≤ m) (hk : 1 ≤ k)
    {R : Type*} [CommRing R] (y : R) : (p : R) ^ (k + m) ∣
      (1 + (p : R) ^ k * y) ^ (p ^ (m - 1) * (p - 1)) - (1 - (p : R) ^ (k + m - 1) * y) := by
  obtain ⟨c, hc⟩ := (show (p : R) ^ (k + 1) ∣ ((p : R) ^ k * y) ^ 2 by
    rw [mul_pow, ← pow_mul]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _).trans
    (x8d _ (p - 1))
  let w : R := ↑(p - 1) * y + p * c; let t := k + m - 1
  obtain ⟨r, hr⟩ := x98 p hodd hk (m - 1) w
  rw [show k + (m - 1) = t by omega, show t + 1 = k + m by omega] at hr; refine ⟨r + y + c, ?_⟩
  rw [pow_mul', eq_add_of_sub_eq hc, show (p : R) ^ (k + 1) * c + (1 + ↑(p - 1) * (p ^ k * y))
    = 1 + p ^ k * w by simp only [w, pow_succ]; ring, eq_add_of_sub_eq hr,
    show k + m - 1 = t from rfl, show k + m = t + 1 by omega]
  simp only [w, pow_succ, Nat.cast_sub hp.out.one_le, Nat.cast_one]; ring
private lemma x4e {R : Type*} [CommRing R] {π u h : R} (d : R) {n : ℕ} (hn : 1 ≤ n)
    (hu : π ^ n ∣ u - 1) (hh : π ^ (n + 1) ∣ h - (1 + d)) (hc : π ^ (n + 1) ∣ u - 1 + d) :
    π ^ (n + 1) ∣ u * h - 1 := by
  have h1 := pow_dvd_pow π n.le_succ; have hd : π ^ n ∣ d := by
      simpa only [add_sub_cancel_left] using dvd_sub (h1.trans hc) hu
  convert dvd_add (dvd_add hc hh) ((pow_dvd_pow _ (by omega)).trans
    (pow_add π n n ▸ mul_dvd_mul hu (dvd_add (h1.trans hh) hd))) using 1; ring
private lemma x26 {p s : ℕ} (hp : p.Prime) {R : Type*} [CommRing R] {ξ : R}
    (hpow : ξ ^ (p ^ (s + 1)) = 1) (hne : ξ ^ (p ^ s) ≠ 1) :
    IsPrimitiveRoot ξ (p ^ (s + 1)) := by
  obtain ⟨t, ht, ho⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)
  have e : t = s + 1 := ht.antisymm <| by_contra fun _ => hne <| by
    rw [show s = t + (s - t) by omega, pow_add, pow_mul, ← ho, pow_orderOf_eq_one, one_pow]
  exact (IsPrimitiveRoot.iff_def _ _).mpr ⟨hpow, fun _ h => e ▸ ho ▸ orderOf_dvd_of_pow_eq_one h⟩
private lemma w0b {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {R : Type*} [CommRing R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ (p ^ m)) : IsPrimitiveRoot (ζ ^ p ^ (m - 1)) p := by
  simpa [show p ^ m = p ^ (m - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hm],
    Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] using
    hζ.pow_of_dvd (pow_ne_zero _ hp.ne_zero) (pow_dvd_pow p (m.sub_le 1))
private noncomputable def q35 (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (ζ : R)
    (f : R[X]) : R[X] := contract p (∏ j : ZMod p, f.comp (C (ζ ^ j.val) * X))
private lemma xa1 {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ p) (Q : R[X]) :
    expand R p (q35 p ζ Q) = ∏ j : ZMod p, Q.comp (C (ζ ^ j.val) * X) := by
  set P := ∏ j : ZMod p, Q.comp (C (ζ ^ j.val) * X)
  have h : P.comp (C ζ * X) = P := by
    rw [Polynomial.prod_comp]; refine Fintype.prod_equiv (.addRight 1) _ _ fun _ => ?_
    rw [comp_assoc]; simp [← mul_assoc, ← pow_succ, ZMod.val_add, ZMod.val_one,
      s2_pmod hζ.pow_eq_one]
  ext n; rw [q35, coeff_expand hp.out.pos]; split_ifs with hd
  · rw [coeff_contract hp.out.ne_zero, Nat.div_mul_cancel hd]
  · refine (by_contra fun h0 => hd <| hζ.dvd_of_pow_eq_one n <| mul_left_cancel₀ h0 ?_).symm
    have hc := congrArg (·.coeff n) h; simp only [comp_eq_sum_left, sum_def, finsetSum_coeff,
      mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      sum_ite_eq] at hc; rw [if_pos (mem_support_iff.mpr h0)] at hc; rw [hc, mul_one]

section LocalHelpers
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
private noncomputable def q1e : ℤ_[p] →+* s1_O p K where
  toFun a := ⟨algebraMap ℚ_[p] K a,
    (s1_Om p K).mpr ((integralClosure (PadicInt.subring p) K).algebraMap_mem ⟨a.1, a.2⟩)⟩
  map_one' := Subtype.ext (map_one _); map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (by simp); map_add' _ _ := Subtype.ext (by simp)
private noncomputable def x32 {n : ℕ} (hn : n ≠ 0) {x : K} (hx : x ^ n = 1) :
    s1_O p K := ⟨x, (s1_Om p K).mpr ⟨X ^ n - 1, monic_X_pow_sub_C _ hn, by simp [hx]⟩⟩
private lemma x0b [FiniteDimensional ℚ_[p] K] {x : K} (h : x ∈ s1_O p K) :
    spectralNorm ℚ_[p] K x ≤ 1 :=
  let ⟨P, m, e⟩ := (s1_Om p K).mp h; (norm_root_le_spectralValue (f := spectralAlgNorm ℚ_[p] K)
    isPowMul_spectralNorm isNonarchimedean_spectralNorm (m.map (PadicInt.subring p).subtype)
    (by rwa [aeval_def, eval₂_map])).trans
    ((spectralValue_le_one_iff (m.map _)).mpr fun n => by rw [coeff_map]; exact (P.coeff n).2)
private noncomputable def q24 [FiniteDimensional ℚ_[p] K] : s1_O p K →* ℤ_[p] :=
  ⟨⟨fun x => ⟨Algebra.norm ℚ_[p] x.1, (by
      simpa [← spectralNorm_extends (L := ℚ_[p])] using x0b
        ((s1_Om p ℚ_[p]).mpr (Algebra.isIntegral_norm ℚ_[p] ((s1_Om p K).mp x.2))))⟩,
    Subtype.ext (map_one _)⟩, fun a b => Subtype.ext (map_mul _ a.1 b.1)⟩
private lemma s2_ker [FiniteDimensional ℚ_[p] K] {m : ℕ} {u : (s1_O p K)ˣ} :
    u ∈ (Units.map ((PadicInt.toZModPow m).toMonoidHom.comp q24)).ker ↔
      ∃ z : ℤ_[p], Algebra.norm ℚ_[p] (u : K) = 1 + (p : ℚ_[p]) ^ m * z := by
  rw [MonoidHom.mem_ker, Units.ext_iff]; change PadicInt.toZModPow m _ = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow m), ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact
    ⟨fun ⟨z, h⟩ => ⟨z, eq_add_of_sub_eq' (congrArg (·.1) h)⟩,
      fun ⟨z, h⟩ => ⟨z, Subtype.ext (sub_eq_of_eq_add' h)⟩⟩

variable [FiniteDimensional ℚ_[p] K]
private lemma q38 {π x : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1) :
    IsUnit x ↔ ¬π ∣ x := by
  rw [x08]; refine ⟨fun ⟨a, v⟩ ⟨q, e⟩ => ?_, fun h => ?_⟩
  · have e : x.1 = π.1 * q.1 := congrArg (·.1) e; have b := right_ne_zero_of_mul (e ▸ a)
    rw [e, nV_m p K h0 b, h1] at v
    linarith [((q28 p K _).mp q.2).resolve_left b]
  · have a : x.1 ≠ 0 := fun e => h ⟨0, Subtype.ext (by
      simp only [e, mul_zero, ZeroMemClass.coe_zero])⟩
    have := ((q28 p K x.1).mp x.2).resolve_left a
    exact ⟨a, by_contra fun _ => h ⟨⟨x.1 * (π : K)⁻¹, (q28 p K _).mpr
      (.inr (by rw [nV_m p K a (inv_ne_zero h0), q1a p K h0, h1]; omega))⟩,
      Subtype.ext (by change _ = (π : K) * _; rw [mul_comm, inv_mul_cancel_right₀ h0])⟩⟩
private lemma x29 {π y : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1)
    (hy : π ∣ y) : IsUnit (1 + y) :=
  (q38 h0 h1).mpr fun h => (q38 h0 h1).mp isUnit_one (by
      simpa only [add_sub_cancel_right] using dvd_sub h hy)
private lemma x9d {x : K} (h0 : x ≠ 0) (h1 : q00 p K x = 1) :
    ∀ n : ℤ, q00 p K (x ^ n) = n
  | .ofNat _ => by simp [nV_pw p K h0, h1]
  | .negSucc _ => by rw [zpow_negSucc, q1a p K (pow_ne_zero _ h0), nV_pw p K h0, h1,
      Int.negSucc_eq]; push_cast; ring
private lemma x59 {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1)
    {x : K} (hx : x ≠ 0) : ∃ u : (s1_O p K)ˣ, x = (u : K) * (π : K) ^ q00 p K x := by
  have hz := zpow_ne_zero (q00 p K x) h0; have hi := inv_ne_zero hz
  have hv : q00 p K (x * ((π : K) ^ q00 p K x)⁻¹) = 0 := by
    simp only [nV_m p K hx hi, q1a p K hz, x9d h0 h1, add_neg_cancel]
  obtain ⟨u, hu⟩ := (x08 p K
    ⟨_, (q28 p K _).mpr (.inr hv.ge)⟩).mpr ⟨mul_ne_zero hx hi, hv⟩
  exact ⟨u, by rw [congrArg (·.1) hu, inv_mul_cancel_right₀ hz]⟩
private lemma x75 {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1) :
    ∃ u : (s1_O p K)ˣ, (p : s1_O p K) = u * π ^ q18 p K := by
  have _ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨u, hu⟩ := x59 h0 h1 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact ⟨u, Subtype.ext (by rwa [x4f, zpow_natCast] at hu)⟩
private lemma x8e {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1) :
    π ∣ (p : s1_O p K) :=
  (x75 h0 h1).choose_spec ▸ dvd_mul_of_dvd_right (dvd_pow_self _ fun e =>
    Module.finrank_pos.ne' (by simpa only [e, zero_mul] using (x1e p K).symm)) _
private lemma x8a {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1)
    {a : ℤ_[p]} : π ∣ q1e (K := K) a ↔ (p : ℤ_[p]) ∣ a :=
  ⟨fun h => by_contra fun hn => (q38 h0 h1).mp ((x8b hn).map _) h,
    fun ⟨_, e⟩ => by rw [e, map_mul, map_natCast]; exact dvd_mul_of_dvd_left (x8e h0 h1) _⟩
private lemma xa0 {k : ℕ} {a : ℤ_[p]} :
    (p : s1_O p K) ^ k ∣ q1e (K := K) a → (p : ℤ_[p]) ^ k ∣ a := fun ⟨q, e⟩ =>
  (q13 p k a).mpr <| by
    let _ := spectralNorm.normedField ℚ_[p] K
    have h := congrArg (fun x : s1_O p K => ‖x.1‖) e
    rw [Submonoid.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow, show ((p :
      s1_O p K) : K) = algebraMap ℚ_[p] K p by simp, show ‖algebraMap ℚ_[p] K p‖ = (p :
      ℝ)⁻¹ from (spectralNorm_extends _).trans Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
      at h
    exact (spectralNorm_extends (L := K) (a : ℚ_[p])).symm.trans_le
      (h.trans_le (mul_le_of_le_one_right (by positivity) (x0b q.2)))
private lemma x77 {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1) :
    CharP (s1_O p K ⧸ Ideal.span {π}) p := ⟨fun n => by
  rw [← map_natCast ((Ideal.Quotient.mk (.span {π})).comp (q1e (p := p) (K := K))),
    RingHom.comp_apply, q0d,
    x8a h0 h1, ← x25, map_natCast, ZMod.natCast_eq_zero_iff]⟩
private lemma x2a (hi : s1_f p K = 1) {π x : s1_O p K} (h0 : (π : K) ≠ 0)
    (h1 : q00 p K π = 1) {n : ℕ} (hx : π ^ n ∣ x) :
    ∃ c : Fin p, π ^ (n + 1) ∣ x + c.1 * π ^ n := by
  obtain ⟨q, rfl⟩ := hx; have hp : p.Prime := Fact.out; have _ := x77 h0 h1
  let Q := s1_O p K ⧸ Ideal.span {π}; let g := ZMod.castHom dvd_rfl Q
  have hc : Nat.card (s1_O p K ⧸ s1_I p K 1) = p := by
    simpa only [hi, pow_one] using x8f p K
  have hs := Ideal.Quotient.factor_surjective (S := s1_I p K 1) (T := .span {π}) fun _ h =>
    Ideal.mem_span_singleton.mpr <| by_contra fun hn => hp.ne_one <| hc.symm.trans <|
      @Nat.card_unique _ ⟨0⟩ <| Ideal.Quotient.subsingleton_iff.mpr <|
        Ideal.eq_top_of_isUnit_mem _ h ((q38 h0 h1).mpr hn)
  have _ := Nat.finite_of_card_ne_zero (hc ▸ hp.ne_zero); have _ : Finite Q := .of_surjective _ hs
  let _ : Fintype Q := .ofFinite Q; have _ : Nontrivial Q :=
    ⟨⟨0, 1, fun h => (q38 h0 h1).mp isUnit_one (q0d.mp h.symm)⟩⟩
  obtain ⟨z, hz⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, le_antisymm
    (Fintype.card_le_of_injective g g.injective) (by
      simpa only [← Nat.card_eq_fintype_card, ← hc,
        Nat.card_zmod] using Nat.card_le_card_of_surjective _ hs)⟩).2
    (Ideal.Quotient.mk (.span {π}) (-q))
  obtain ⟨r, hr⟩ := q0d.mp <| show Ideal.Quotient.mk (.span {π}) (q + z.val) = 0 by
    rw [map_add, map_natCast, ← map_natCast g, ZMod.natCast_zmod_val, hz, map_neg, add_neg_cancel]
  exact ⟨⟨z.val, z.val_lt⟩, r, by linear_combination π ^ n * hr⟩
private lemma x86 [IsGalois ℚ_[p] K] {π ζ : s1_O p K} (h0 : (π : K) ≠ 0)
    (h1 : q00 p K π = 1) (hζ : IsPrimitiveRoot (ζ : K) p) (hπζ : π ∣ 1 - ζ) (f : ℤ_[p][X])
    {k : ℕ} (hk : 1 ≤ k) : C ((p : s1_O p K) ^ k) ∣
      (q35 p ζ)^[k] (f.map q1e) - (q35 p ζ)^[k - 1] (f.map q1e) := by
  have hp : p.Prime := Fact.out; have hpn := hp.ne_zero; have _ := x77 h0 h1
  have _ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let R := s1_O p K; let F n := (q35 p ζ)^[n] (f.map (q1e (K := K)))
  have hF n : F (n + 1) = q35 p ζ (F n) := Function.iterate_succ_apply' _ n _
  let mk := Ideal.Quotient.mk (Ideal.span {π}); let sh (Q : R[X]) (j : ZMod p) :=
    Q.comp (C (ζ ^ j.val) * X)
  have hsh Q j : (sh Q j).map mk = Q.map mk := by
    simp [sh, Polynomial.map_comp, show mk ζ = 1 from (sub_eq_zero.mp (q0d.mpr hπζ)).symm]
  have hbp {x : R} (hx : ∀ σ : Gal(K/ℚ_[p]), σ x.1 = x.1) (hπ : π ∣ x) : (p : R) ∣ x := by
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp <| by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ_[p] K),
        IntermediateField.fixingSubgroup_bot]; exact fun σ => hx σ.1
    have ha : q1e ⟨q, by
      simpa only [← spectralNorm_extends (L := K),
        hq] using x0b x.2⟩ = x :=
      Subtype.ext hq
    obtain ⟨c, hc⟩ := (x8a h0 h1).mp (ha ▸ hπ); exact ⟨q1e c, by
        simp only [← ha, hc, map_mul, map_natCast]⟩
  have hrg : ∀ n (σ : Gal(K/ℚ_[p])), ((F n).map R.subtype).map σ.toRingHom = (F n).map R.subtype :=
    Nat.rec (fun σ => Polynomial.ext fun _ => by
      simp only [F, Function.iterate_zero, id_eq, coeff_map]; exact σ.commutes _)
      fun n ih σ => Polynomial.ext fun i => by
        set G := (∏ j, sh (F n) j).map R.subtype
        simpa [hF, q35, coeff_contract hpn, coeff_map, G, sh] using congrArg (·.coeff (i * p))
          (show G.map σ.toRingHom = G by
            simp only [G, sh, Polynomial.map_prod, Polynomial.map_comp, Polynomial.map_mul,
              Polynomial.map_C, Polynomial.map_X, ih σ]
            refine Fintype.prod_equiv (hζ.autToPow ℚ_[p] σ).mulLeft _ _ fun j =>
              congrArg (fun a => ((F n).map R.subtype).comp (C a * X)) ?_
            change σ (ζ.1 ^ j.val) = ζ.1 ^ (_ * j).val; rw [map_pow, ← hζ.autToPow_spec ℚ_[p] σ,
              ← pow_mul, ← s2_pmod hζ.pow_eq_one, ← ZMod.val_mul])
  have hfx n i (σ : Gal(K/ℚ_[p])) : σ ((F n).coeff i).1 = ((F n).coeff i).1 := by
    have h := congrArg (·.coeff i) (hrg n σ); simp only [coeff_map] at h; exact h
  induction k, hk using Nat.le_induction with
  | base =>
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_; rw [pow_one]
    refine hbp (x := (F 1 - F 0).coeff i) (fun _ => by simp [hfx]) (q0d.mp ?_)
    rw [coeff_sub]; change mk ((q35 p ζ (F 0)).coeff i - (F 0).coeff i) = 0
    have h1' : ((q35 p ζ (F 0)).map mk).coeff i = mk ((F 0).coeff i) ^ p := by
      rw [q35, map_contract hpn, ← coe_mapRingHom mk, map_prod,
        prod_congr rfl fun j _ => (congrFun (coe_mapRingHom mk) _).trans (hsh (F 0) j),
        prod_const, card_univ, ZMod.card, coeff_contract hpn, ← map_frobenius_expand p, coeff_map,
        mul_comm i p, coeff_expand_mul' hp.pos, coeff_map, frobenius_def]
    rw [map_sub, ← coeff_map, h1', show (F 0).coeff i = q1e (f.coeff i) from coeff_map _ _,
      ← map_pow, ← map_sub, ← map_pow, ← map_sub]
    exact q0d.mpr ((x8a h0 h1).mpr ((x25 (a := f.coeff i ^ p - f.coeff i)).mp
      (by rw [map_sub, map_pow, ZMod.pow_card, sub_self])))
  | succ k hk ih =>
    obtain ⟨u, hu⟩ := ih; let a := F (k - 1); let d := C ((p : R) ^ k)
    have halg (x y z w v : R[X]) :
        (x + y * z) * (y * w + v) - x * v = y * (x * w + z * (y * w + v)) := by ring
    have hpr (s : Finset (ZMod p)) : ∃ S, ∏ j ∈ s, sh (F k) j - ∏ j ∈ s, sh a j = d * S ∧
        S.map mk = #s * u.map mk * a.map mk ^ (#s - 1) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by
        simp only [prod_empty, sub_self, mul_zero, Polynomial.map_zero,
          card_empty, Nat.cast_zero, zero_mul, and_self]⟩
      | insert j t ht h1 =>
        obtain ⟨S, hS, hm⟩ := h1; refine ⟨sh a j * S + sh u j * (d * S + ∏ l ∈ t, sh a l), by
          rw [prod_insert ht, prod_insert ht, show sh (F k) j = sh a j + d * sh u j by
            dsimp [sh]; rw [eq_add_of_sub_eq (show F k - a = _ from hu), add_comm, add_comp,
              mul_comp, C_comp], eq_add_of_sub_eq hS]; exact halg .., ?_⟩
        have hp' : (∏ l ∈ t, sh a l).map mk = ∏ l ∈ t, (sh a l).map mk := by
          rw [← coe_mapRingHom, map_prod]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp', d,
          hm, hsh, show mk ((p : R) ^ k) = 0 from q0d.mpr (dvd_pow (x8e h0 h1) (by omega)),
          C_0, zero_mul, zero_add, prod_const, card_insert_of_notMem ht, Nat.add_sub_cancel]
        cases #t with
        | zero => simp
        | succ => simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    obtain ⟨S, hS, hm⟩ := hpr univ; refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_
    have ha : (F (k + 1) - F k).coeff i = (p : R) ^ k * S.coeff (i * p) := by
      dsimp [sh] at hS; rw [coeff_sub, hF, congrArg (·.coeff i) (Nat.sub_add_cancel hk ▸ hF _ :
        F k = q35 p ζ a), q35, q35, coeff_contract hpn, coeff_contract hpn, ← coeff_sub,
        hS, coeff_C_mul]
    change (p : R) ^ (k + 1) ∣ (F (k + 1) - F k).coeff i; rw [ha, pow_succ]
    refine mul_dvd_mul_left _ <| hbp (fun σ => mul_left_cancel₀
      (pow_ne_zero k (Nat.cast_ne_zero.mpr hpn)) <| by
        have h : ((F (k + 1)).coeff i).1 - ((F k).coeff i).1 = p ^ k * (S.coeff (i * p)).1 := by
          simpa using congrArg (·.1) ha
        have hs := congrArg σ h; simp only [map_sub, map_mul, map_pow, map_natCast, hfx] at hs
        exact hs.symm.trans h) <|
      q0d.mp (by change mk _ = 0; rw [← coeff_map, hm]; simp only [card_univ, ZMod.card,
        CharP.cast_eq_zero, zero_mul, coeff_zero])

end LocalHelpers
private lemma x72 {p m : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hm : 1 ≤ m) {K : Type*}
    [Field K] [Algebra ℚ_[p] K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    IsIntegral ℚ_[p] (1 - ζ) ∧ (minpoly ℚ_[p] (1 - ζ)).natDegree = p ^ (m - 1) * (p - 1) ∧
      (minpoly ℚ_[p] (1 - ζ)).coeff 0 = p := by
  have h1 := hp.out; have := h1.pos; let d := p ^ (m - 1) * (p - 1)
  have hev := (hodd.tsub_odd odd_one).mul_left (p ^ (m - 1))
  let P := cyclotomic (p ^ m) ℤ_[p]; let Q := P.comp (1 - X)
  have hPd : P.natDegree = d := by rw [natDegree_cyclotomic, Nat.totient_prime_pow h1 (by omega)]
  have h1d : (1 - X : ℤ_[p][X]).natDegree = 1 := by compute_degree!
  have hQd : Q.natDegree = d := by rw [natDegree_comp, hPd, h1d, mul_one]
  have hQm : Q.Monic := by
    rw [Monic, leadingCoeff_comp (h1d.symm ▸ one_ne_zero), (cyclotomic.monic _ _).leadingCoeff,
      one_mul, hPd, leadingCoeff, h1d, coeff_sub, coeff_one, if_neg one_ne_zero, coeff_X_one,
      zero_sub, hev.neg_one_pow]
  have hQ0 : Q.coeff 0 = p := by
    rw [coeff_zero_eq_eval_zero, eval_comp, show P = _ from
      Nat.sub_add_cancel hm ▸ cyclotomic_prime_pow_eq_geom_sum h1]; simp [eval_finsetSum]
  have hmd : Q.map PadicInt.toZMod = X ^ d := by
    rw [Polynomial.map_comp, map_cyclotomic, show cyclotomic (p ^ m) (ZMod p) = (X - 1) ^ d by
      simpa [show p ^ m - p ^ (m - 1) = d by dsimp [d]; rw [Nat.mul_sub_left_distrib, mul_one,
        ← pow_succ, Nat.sub_add_cancel hm]] using cyclotomic_mul_prime_pow_eq (ZMod p)
        (Nat.not_dvd_of_pos_of_lt one_pos h1.one_lt) hm, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, pow_comp, sub_comp, X_comp, one_comp,
      show (1 - X - 1 : (ZMod p)[X]) = -X by ring, neg_pow, hev.neg_one_pow, one_mul]
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne_zero
  have hpP := (Ideal.span_singleton_prime hp0).mpr PadicInt.irreducible_p.prime
  have hr : aeval (1 - ζ) (Q.map (algebraMap ℤ_[p] ℚ_[p])) = 0 := by
    simpa [Q, P, Polynomial.map_comp, aeval_def, ← eval_map] using
      hζ.isRoot_cyclotomic (pow_pos h1.pos m)
  have e := (minpoly.eq_of_irreducible_of_monic
    ((IsPrimitive.irreducible_iff_irreducible_map_fraction_map hQm.isPrimitive).mp <|
      (hQm.isEisensteinAt_of_mem_of_notMem hpP.ne_top (fun {n} hn => Ideal.mem_span_singleton.mpr <|
        x25.mp <| by simpa [coeff_map, (hQd ▸ hn).ne] using congrArg (·.coeff n) hmd) fun h =>
        x76 <| (mul_dvd_mul_iff_left hp0).mp <| by
          rw [hQ0, Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq] at h
          simpa only [mul_one] using h).irreducible
        hpP hQm.isPrimitive (hQd ▸ mul_pos (by positivity) (Nat.sub_pos_of_lt h1.one_lt)))
    hr (hQm.map _)).symm
  exact ⟨⟨_, hQm.map _, hr⟩, e ▸ (hQm.natDegree_map _).trans hQd, by
      simp only [e, coeff_map, hQ0, map_natCast]⟩
private lemma x4a (p : ℕ) [Fact p.Prime] (hodd : Odd p) {n : ℕ} (hn : 1 ≤ n)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ (p ^ n)) : p ^ (n - 1) * (p - 1) ≤ Module.finrank ℚ_[p] K := by
  obtain ⟨hi, hd, _⟩ := x72 hodd hn hξ; rw [← hd, ← IntermediateField.adjoin.finrank hi]
  exact Nat.le_of_dvd Module.finrank_pos ⟨_, (Module.finrank_mul_finrank ℚ_[p] _ K).symm⟩
private lemma w04 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {m : ℕ} (hm : 1 ≤ m) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ m)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤) :
    Module.finrank ℚ_[p] K = p ^ (m - 1) * (p - 1) ∧ Normal ℚ_[p] K ∧
    Algebra.norm ℚ_[p] (1 - ζ) = (p : ℚ_[p]) ∧ s1_f p K = 1 ∧
    q18 p K = p ^ (m - 1) * (p - 1) ∧ IsUniformizer p K (1 - ζ) ∧
    pPowerRootsCard p K = p ^ m := by
  classical
  have h1 := hp.out.one_lt; have hpm := pow_pos hp.out.pos m; have _ : NeZero (p ^ m) := ⟨hpm.ne'⟩
  obtain ⟨hint, hd, hQ0⟩ := x72 hodd hm hζ
  let pb := (IntermediateField.adjoin.powerBasis hint).map <| (IntermediateField.equivOfEq
    (top_unique fun _ _ => Algebra.adjoin_le (Set.singleton_subset_iff.mpr <|
      show ζ ∈ IntermediateField.adjoin ℚ_[p] ({1 - ζ} : Set K) by
        simpa only [sub_sub_cancel] using sub_mem (one_mem _)
          (IntermediateField.mem_adjoin_simple_self ℚ_[p] (1 - ζ)))
      (hgen ▸ Algebra.mem_top))).trans IntermediateField.topEquiv
  have hpbd : pb.dim = p ^ (m - 1) * (p - 1) :=
    (IntermediateField.adjoin.powerBasis_dim hint).trans hd
  have hdK := pb.finrank.trans hpbd
  have hn : Algebra.norm ℚ_[p] (1 - ζ) = p := by
    simpa [show pb.gen = 1 - ζ from rfl, hpbd, ((hodd.tsub_odd odd_one).mul_left _).neg_one_pow,
      hQ0] using Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  have : IsSplittingField ℚ_[p] K (X ^ p ^ m - 1) := ⟨by simpa using X_pow_sub_one_splits hζ,
    top_unique <| hgen ▸ Algebra.adjoin_mono (Set.singleton_subset_iff.mpr <|
      (mem_rootSet_of_ne (by
        simpa only [ne_eq,
          map_one] using X_pow_sub_C_ne_zero hpm (1 : ℚ_[p]))).mpr
        (by rw [aeval_def, eval₂_sub, eval₂_X_pow, eval₂_one, hζ.pow_eq_one, sub_self]))⟩
  have hnm : Normal ℚ_[p] K := .of_isSplittingField (X ^ p ^ m - 1)
  have : IsGalois ℚ_[p] K := ⟨⟩
  have hm1 := one_lt_pow₀ h1 (by omega : m ≠ 0); have h0 := sub_ne_zero.mpr (hζ.ne_one hm1).symm
  have hle {a b : K} (ha : IsPrimitiveRoot a (p ^ m)) (hb : IsPrimitiveRoot b (p ^ m)) :
      q00 p K (1 - a) ≤ q00 p K (1 - b) := by
    obtain ⟨k, _, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
    have e : 1 - a ^ k = (1 - a) * ∑ j ∈ range k, a ^ j := by rw [mul_comm, geom_sum_mul_neg]
    obtain ⟨c, d⟩ := mul_ne_zero_iff.mp (e ▸ sub_ne_zero.mpr (hb.ne_one hm1).symm)
    rw [e, nV_m p K c d]; exact le_add_of_nonneg_right
      (((q28 p K (∑ j ∈ range k, a ^ j)).mp
        (sum_mem fun j _ => pow_mem (x32 hpm.ne' ha.pow_eq_one).2 j)).resolve_left d)
  have hv : ∀ s : Finset Gal(K/ℚ_[p]), q00 p K (∏ σ ∈ s, σ (1 - ζ)) =
      s.card * q00 p K (1 - ζ) := Finset.induction
    (by simpa using ((x08 p K 1).mp isUnit_one).2) fun σ s hs ih => by
      have hσ := hζ.map_of_injective σ.injective
      rw [prod_insert hs, card_insert_of_notMem hs, nV_m p K ((map_ne_zero_iff σ
        σ.injective).mpr h0) (prod_ne_zero_iff.mpr fun τ _ => (map_ne_zero_iff τ τ.injective).mpr
          h0), ih, map_sub, map_one, (hle hσ hζ).antisymm (hle hζ hσ)]; push_cast; ring
  have hr := (w18 p K (Nat.cast_ne_zero.mpr hp.out.ne_zero)).symm.trans
    (w00 p K (algebraMap ℚ_[p] K (p : ℚ_[p])))
  rw [Padic.valuation_p, mul_one, ← hn, Algebra.norm_eq_prod_automorphisms, hv, card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at hr
  have hv1 : (s1_f p K : ℤ) * q00 p K (1 - ζ) = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (by linear_combination hr.symm)
  have hi := le_antisymm (by exact_mod_cast Int.le_of_dvd one_pos ⟨_, hv1.symm⟩)
    (x67 p K).1
  refine ⟨hdK, hnm, hn, hi, by simpa only [hi, mul_one, hdK] using x1e p K,
    (q14 p K _).mpr ⟨h0, by simpa only [hi, Nat.cast_one, one_mul] using hv1⟩, ?_⟩
  change Nat.card {x : K | ∃ n, x ^ p ^ n = 1} = _
  rw [show {x : K | ∃ n, x ^ p ^ n = 1} = ↑(nthRootsFinset (p ^ m) (1 : K)) from Set.ext fun x =>
    ⟨fun hx => (mem_nthRootsFinset hpm _).mpr <| by_contra fun hne => by
      let n := Nat.find hx; let k := n - m - 1; have : m < n := lt_of_not_ge fun h => hne (by
        rw [← Nat.add_sub_of_le h, pow_add, pow_mul, Nat.find_spec hx, one_pow])
      exact (hdK ▸ x4a p hodd m.succ_pos K (x26 hp.out
        (ξ := x ^ p ^ k) (by
          simpa only [← pow_mul, ← pow_add, show k + (m + 1) = n by omega] using Nat.find_spec hx)
        (by
          simpa [← pow_mul, ← pow_add, show k + m = n - 1 by omega] using
            Nat.find_min hx (by omega)))).not_gt
        (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right h1 (by omega)) (by omega)),
      fun h => ⟨m, (mem_nthRootsFinset hpm _).mp h⟩⟩, x9f hpm hζ, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, card_image_of_injOn fun _ a _ b => hζ.injOn_pow a b, card_range]

/-- For odd prime `p`, `m ≥ 1`, and `K = ℚ_[p](ζ_{p^m})`, `N_{K/ℚ_[p]}(𝒪_Kˣ) = 1 + p^m ℤ_[p]`. -/
theorem cyclotomic_padic_unit_norm_eq (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {m : ℕ} (hm : 1 ≤ m) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ m)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤) :
    Set.range (fun u : (integralClosure (PadicInt.subring p) K)ˣ => Algebra.norm ℚ_[p] (u : K)) =
      {y : ℚ_[p] | ∃ z : ℤ_[p], y = 1 + (p : ℚ_[p]) ^ m * (z : ℚ_[p])} := by
  classical
  have := hp.out.pos; have _ : NeZero (p ^ m) := ⟨by positivity⟩; let R := s1_O p K
  obtain ⟨hdK, hnm, _, hi, hrK, hu0, _⟩ := w04 p hodd hm K hζ hgen
  have _ := hnm; have _ : IsGalois ℚ_[p] K := ⟨⟩; let ζR : R := x32 ‹NeZero _›.out hζ.pow_eq_one
  let π : R := 1 - ζR; obtain ⟨h0, h1⟩ := (q14 p K π.1).mp hu0
  let ζ₁ := ζR ^ p ^ (m - 1); have hζ₁ : IsPrimitiveRoot (ζ₁ : K) p :=
    w0b hp.out hm hζ
  ext y; refine ⟨fun ⟨u', hu⟩ => hu ▸ ?_, fun ⟨z, hz⟩ => ?_⟩
  · let u : Rˣ := Units.map (x15 p K).symm.toRingHom.toMonoidHom u'
    have hap : ∀ k, ∃ f : ℤ_[p][X], π ^ k ∣ u.1 - (f.map q1e).eval ζR :=
      Nat.rec ⟨0, by simp⟩ fun k ⟨f, hf⟩ => let ⟨c, hc⟩ := x2a hi h0 h1 (dvd_neg.mpr hf)
        ⟨f + C (c.1 : ℤ_[p]) * (1 - X) ^ k, by convert dvd_neg.mpr hc using 1; simp [π]; ring⟩
    obtain ⟨f, hf⟩ := hap (q18 p K * m); let fR := f.map (q1e (K := K))
    let x := fR.eval ζR; let F k := (q35 p ζ₁)^[k] fR
    have h1x : (p : ℤ_[p]) ^ m ∣ q24 u.1 - q24 x := xa0 (K := K) <| q0d.mp <| by
      obtain ⟨u0, hu1⟩ := x75 h0 h1
      obtain ⟨w, hw⟩ := (pow_mul π _ m ▸ pow_dvd_pow_of_dvd
        (⟨↑u0⁻¹, by rw [hu1, mul_comm, u0.inv_mul_cancel_left]⟩ : (p : R) ∣ _) m).trans hf
      let g (σ : Gal(K/ℚ_[p])) (a : R) : R :=
        ⟨σ a.1, (s1_Om p K).mpr (((s1_Om p K).mp a.2).map (σ.restrictScalars (PadicInt.subring p)))⟩
      simp only [map_sub, show ∀ a, q1e (q24 a) = ∏ σ, g σ a from fun a => Subtype.ext
        (by rw [SubmonoidClass.coe_finsetProd]; exact Algebra.norm_eq_prod_automorphisms ℚ_[p] a.1),
        map_prod, sub_eq_zero]
      exact prod_congr rfl fun σ _ => sub_eq_zero.mp <| q0d.mpr
        ⟨g σ w, Subtype.ext (by simpa [g] using congrArg (σ ·.1) hw)⟩
    have hit : ∀ r ≤ m, ∀ b : R, (F r).eval (b ^ p ^ r) =
        ∏ a : Fin (p ^ r), fR.eval (ζR ^ (a.1 * p ^ (m - r)) * b) :=
      Nat.rec (fun _ b => by rw [show p ^ 0 = 1 from rfl, Fin.prod_univ_one]; simp [F])
        fun r ih _ b => by
        let t := m - (r + 1); have hsp := congrArg (·.eval (b ^ p ^ r))
          (xa1 (x38 (T := R) hζ₁) (F r))
        simp only [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, eval_prod, eval_mul,
          eval_C] at hsp
        rw [show F (r + 1) = _ from Function.iterate_succ_apply' _ r _, pow_succ, pow_mul, hsp,
          x43 fun j => (F r).eval (ζ₁ ^ j * b ^ p ^ r), prod_congr rfl fun j _ =>
            show _ = ∏ a : Fin (p ^ r), fR.eval (ζR ^ ((p * a.1 + j.1) * p ^ t) * b) by
              rw [show ζ₁ ^ j.1 * b ^ p ^ r = (ζR ^ (j.1 * p ^ t) * b) ^ p ^ r by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
                  show t + r = m - 1 by omega, mul_comm (p ^ _)], ih (by omega)]
              exact prod_congr rfl fun _ _ => by
                rw [← mul_assoc, ← pow_add, show m - r = t + 1 by omega, pow_succ']; congr 2; ring,
          prod_comm]
        exact (Fintype.prod_prod_type fun y : Fin (p ^ r) × Fin p =>
          fR.eval (ζR ^ ((p * y.1.1 + y.2.1) * p ^ t) * b)).symm.trans
          (Fintype.prod_equiv finProdFinEquiv _ _ fun ⟨_, _⟩ => by
            dsimp [finProdFinEquiv]; congr 3; ring)
    have hgd : (F m).eval 1 = (F (m - 1)).eval 1 * q1e (q24 x) := Subtype.ext <| by
      let g k := (fR.eval (ζR ^ k)).1; have hp' : p ^ m = p ^ (m - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      have hev r (hr : r ≤ m) : ((F r).eval 1).1 = ∏ a ∈ range (p ^ r), g (a * p ^ (m - r)) := by
        simpa [g, ← Fin.prod_univ_eq_prod_range, SubmonoidClass.coe_finsetProd] using
          congrArg (·.1) (hit r hr 1)
      let e := Equiv.ofBijective (hζ.autToPow ℚ_[p]) <| (Fintype.bijective_iff_injective_and_card
        _).mpr ⟨fun a b h => AlgEquiv.ext fun _ => Algebra.adjoin_le (S := AlgHom.equalizer
          a.toAlgHom b.toAlgHom) (Set.singleton_subset_iff.mpr <| by
            change a ζ = b ζ; rw [← hζ.autToPow_spec ℚ_[p] a, ← hζ.autToPow_spec ℚ_[p] b, h])
          (hgen ▸ Algebra.mem_top), by
            rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdK,
              ZMod.card_units_eq_totient, Nat.totient_prime_pow hp.out (by omega)]⟩
      change ((F m).eval 1).1 = ((F (m - 1)).eval 1).1 * algebraMap ℚ_[p] K (Algebra.norm ℚ_[p] x.1)
      rw [hev m le_rfl, hev (m - 1) (m.sub_le 1), Nat.sub_self, show m - (m - 1) = 1 by omega,
        ← prod_filter_mul_prod_filter_not (range (p ^ m)) (p ∣ ·),
        Algebra.norm_eq_prod_automorphisms ℚ_[p] x.1]; simp only [pow_zero, pow_one, mul_one]
      rw [show filter (p ∣ ·) (range (p ^ m)) = (range (p ^ (m - 1))).image (· * p) by
          ext; simpa only [mem_filter, mem_range, mem_image, hp'] using
            ⟨fun ⟨h, k, e⟩ => ⟨k, Nat.lt_of_mul_lt_mul_right (by rwa [e, mul_comm] at h),
              e ▸ mul_comm _ _⟩, fun ⟨k, hk, e⟩ =>
              ⟨e ▸ Nat.mul_lt_mul_of_pos_right hk ‹0 < p›, e ▸ dvd_mul_left _ _⟩⟩,
        prod_image fun _ _ _ _ => Nat.eq_of_mul_eq_mul_right ‹_›,
        show filter (¬p ∣ ·) (range (p ^ m)) = univ.image fun σ => (e σ : ZMod (p ^ m)).val by
          ext; simpa [← ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hm] using
            ⟨fun ⟨h, u⟩ => ⟨e.symm u.unit, by simp [ZMod.val_natCast_of_lt h]⟩,
              fun ⟨_, h⟩ => h ▸ ⟨ZMod.val_lt _, by simp⟩⟩,
        prod_image fun _ _ _ _ h => e.injective (Units.ext (ZMod.val_injective _ h))]
      refine congrArg (_ * ·) (prod_congr rfl fun σ _ => ?_)
      simp only [g, x, fR, e, Equiv.ofBijective_apply, eval_map, eval₂_eq_sum_range, map_sum,
        AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul,
        map_pow, show (ζR : K) = ζ from rfl, ← hζ.autToPow_spec ℚ_[p] σ]
      exact sum_congr rfl fun i _ => congrArg (· * _) (σ.commutes (f.coeff i : ℚ_[p])).symm
    have hdv {k} (hk : 1 ≤ k) : (p : R) ^ k ∣ (F k).eval 1 - (F (k - 1)).eval 1 :=
      let ⟨q, hq⟩ := x86 h0 h1 hζ₁ (by
          simpa only [one_pow, π] using sub_dvd_pow_sub_pow 1 ζR _) f hk
      ⟨q.eval 1, by simpa using congrArg (·.eval 1) hq⟩
    have hgc : ∀ r, π ∣ (F r).eval 1 - x := Nat.rec (q0d.mp <| by
        simp [F, x, eval_eq_sum_range, show Ideal.Quotient.mk (Ideal.span {π}) ζR = 1 from
          (sub_eq_zero.mp (q0d.mpr dvd_rfl)).symm])
      fun r ih => by
        simpa using dvd_add ((dvd_pow (x8e h0 h1) r.succ_ne_zero).trans (hdv r.succ_pos)) ih
    obtain ⟨v, hv⟩ := (q38 h0 h1 (x := (F (m - 1)).eval 1)).mpr fun hd =>
      (q38 h0 h1).mp u.isUnit <| by
        convert dvd_add ((dvd_pow_self _ (by
          rw [hrK, ← hdK]; exact (mul_pos Module.finrank_pos hm).ne')).trans hf)
          (dvd_sub hd (hgc (m - 1))) using 1; ring
    obtain ⟨w, hw⟩ := hdv hm
    obtain ⟨z, hz⟩ := dvd_add h1x <| xa0 (K := K) (a := q24 x - 1) ⟨↑v⁻¹ * w, by
      rw [map_sub, map_one]; rw [← hv] at hgd hw; rw [hgd] at hw
      have h1 := congrArg ((↑v⁻¹ : R) * ·) hw
      rwa [mul_sub, ← mul_assoc, v.inv_mul, one_mul, mul_left_comm] at h1⟩
    exact ⟨z, eq_add_of_sub_eq' (by
      rw [sub_add_sub_cancel] at hz
      change (q24 u.1 : ℚ_[p]) - 1 = _
      simpa using congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz)⟩
  · let d := p ^ (m - 1) * (p - 1); let a : ℤ_[p] := 1 + p ^ m * z
    let sq : ∀ j, {x : ℤ_[p] // (p : ℤ_[p]) ^ (m + j) ∣ a * x ^ d - 1} :=
      Nat.rec ⟨1, z, by simp [a]⟩ fun j ⟨x, hx⟩ => let r := hx.choose; ⟨x * (1 + p ^ (j + 1) * r),
        by
          rw [mul_pow, ← mul_assoc, show m + j.succ = m + j + 1 by omega]
          exact x4e (-(p ^ (m + j) * r)) (by omega) hx
            (by simpa [← sub_eq_add_neg, add_comm (j + 1), ← add_assoc] using
              s2_tot hodd hm j.succ_pos r)
            (by rw [hx.choose_spec, add_neg_cancel]; exact dvd_zero _)⟩
    obtain ⟨w, hw⟩ := s2_lim (fun j => (sq j).1) fun j =>
      ⟨(sq j).1 * (sq j).2.choose, by change (sq j).1 * _ - _ = _; ring⟩
    have he : a * w ^ d = 1 := eq_of_sub_eq_zero <| tendsto_nhds_unique
      (((hw.pow d).const_mul a).sub tendsto_const_nhds) <| squeeze_zero_norm
        (fun j => by simpa [Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg] using
          (q13 p j _).mp ((pow_dvd_pow _ (by omega)).trans (sq j).2))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p)))
    obtain ⟨v, hv⟩ := x8b fun h =>
      x76 (he ▸ dvd_mul_of_dvd_right (dvd_pow h (hdK ▸ Module.finrank_pos.ne')) a)
    refine ⟨Units.map ((x15 p K).toRingHom.comp q1e).toMonoidHom v⁻¹, ?_⟩
    change Algebra.norm ℚ_[p] (algebraMap ℚ_[p] K (v⁻¹ : ℤ_[p]ˣ).1) = _
    rw [Algebra.norm_algebraMap, hdK, hz, ← PadicInt.coe_pow]
    exact (congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) (show (v⁻¹ : ℤ_[p]ˣ).1 ^ d = a by
      rw [← mul_one ((v⁻¹ : ℤ_[p]ˣ).1 ^ d), ← he, ← hv, mul_left_comm, ← mul_pow, v.inv_mul,
        one_pow, mul_one])).trans (by simp [a])
private noncomputable def x85 {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Algebra ℚ_[p] K]
    [Field L] [Algebra ℚ_[p] L] [Algebra K L] [IsScalarTower ℚ_[p] K L] :
    s1_O p K →+* s1_O p L where
  toFun x := ⟨algebraMap K L x.1, (s1_Om p L).mpr <| let ⟨P, h, e⟩ := (s1_Om p K).mp x.2; ⟨P, h, by
    rw [← map_zero (algebraMap K L), ← e, eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum]
    refine sum_congr rfl fun k _ => ?_; rw [map_mul, map_pow]; refine congrArg (· * _) ?_
    simp only [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]⟩⟩
  map_zero' := Subtype.ext (map_zero _); map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
private noncomputable def xa6 {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K]
    [Algebra ℚ_[p] K] [Field L] [Algebra ℚ_[p] L] [Algebra K L] [IsScalarTower ℚ_[p] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    s1_O p L →* s1_O p K :=
  have := IsScalarTower.of_algebraMap_eq (R := PadicInt.subring p) (S := K) (A := L) fun r =>
    IsScalarTower.algebraMap_apply ℚ_[p] K L r.1
  ⟨⟨fun x => ⟨Algebra.norm K x.1, (s1_Om p K).mpr (Algebra.isIntegral_norm K ((s1_Om p L).mp x.2))⟩,
    Subtype.ext (map_one _)⟩, fun a b => Subtype.ext (map_mul _ a.1 b.1)⟩
private lemma x79 {p d t : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hdt : p * t = d + t)
    {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {π : s1_O p K} (u0 : (s1_O p K)ˣ)
    (hup : (p : s1_O p K) = u0 * π ^ d)
    (hmp : ∀ r {x : s1_O p K}, π ^ (d + r) ∣ x ↔ (p : s1_O p K) * π ^ r ∣ x)
    {a : (s1_O p K)ˣ} (ha : (p : s1_O p K) * π ^ (t + 1) ∣ a.1 - 1) :
    ∃ v : (s1_O p K)ˣ, a = (v ^ p)⁻¹ := by
  let RK := s1_O p K
  have hnx j (w : RK) (hw : (p : RK) * π ^ (t + 1 + j) ∣ a.1 * w ^ p - 1) :
      ∃ w' : RK, (p : RK) * π ^ (t + 1 + (j + 1)) ∣ a.1 * w' ^ p - 1 ∧ π ^ j ∣ w' - w := by
    obtain ⟨c, hc⟩ := hw; let r := t + 1 + j; let z := -(π ^ r * c)
    have hz : π ^ r ∣ z := ⟨-c, by dsimp [z]; ring⟩
    refine ⟨w * (1 + z), (hmp (r + 1)).mp ?_, -w * π ^ (t + 1) * c,
      by dsimp [z, r]; rw [pow_add]; ring⟩
    rw [mul_pow, ← mul_assoc, ← add_assoc]
    refine x4e (n := d + r) (p * z) (by dsimp [r]; omega) ((hmp r).mpr ⟨c, hc⟩) ?_
      ⟨0, by rw [hc, mul_zero]; dsimp only [z]; rw [mul_neg, ← mul_assoc, add_neg_cancel]⟩
    convert dvd_add ((hmp (r + 1)).mpr ((mul_dvd_mul_left _ ((pow_dvd_pow _ (by dsimp [r]; omega)
      ).trans (pow_mul π r 2 ▸ pow_dvd_pow_of_dvd hz 2))).trans (x8c hodd z)))
      ((pow_dvd_pow π (by
        obtain ⟨k, hk⟩ := hodd; have h1 := hp.out.one_lt; dsimp only [r]
        clear * - hdt hk h1; subst hk; nlinarith [Nat.zero_le (k * j)])).trans
        (pow_mul π r p ▸ pow_dvd_pow_of_dvd hz p))
      using 1
    ring
  let sq : ∀ j, {w : RK // (p : RK) * π ^ (t + 1 + j) ∣ a.1 * w ^ p - 1} :=
    Nat.rec ⟨1, by simpa only [Nat.zero_eq, add_zero, one_pow, mul_one] using ha⟩ fun j x =>
      ⟨(hnx j x.1 x.2).choose, (hnx j x.1 x.2).choose_spec.1⟩
  let _ := spectralNorm.normedField ℚ_[p] K; have _ := spectralNorm.completeSpace ℚ_[p] K
  let ρ := ‖(π : K)‖; have hρ {k} {x : RK} : π ^ k ∣ x → ‖(x : K)‖ ≤ ρ ^ k := fun ⟨q, e⟩ => by
    rw [e, Submonoid.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) k) (x0b q.2)
  have hρ1 : ρ < 1 := lt_of_not_ge fun h => (Padic.norm_p_lt_one (p := p)).not_ge <|
    (one_le_pow₀ (n := d) h).trans <| by
      rw [← norm_pow, ← SubmonoidClass.coe_pow, show π ^ d = ↑u0⁻¹ * (p : RK) by
        rw [hup, u0.inv_mul_cancel_left], Submonoid.coe_mul, norm_mul, mul_comm,
        show ‖((p : RK) : K)‖ = ‖(p : ℚ_[p])‖ from
          (congrArg (spectralNorm ℚ_[p] K) (by simp)).trans (spectralNorm_extends (p : ℚ_[p]))]
      exact mul_le_of_le_one_right (norm_nonneg _) (x0b (↑u0⁻¹ : RK).2)
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric ρ 1 hρ1
    (f := fun j => ((sq j).1 : K)) fun j => by
      rw [dist_comm, dist_eq_norm, ← AddSubgroupClass.coe_sub, one_mul]
      exact hρ (hnx j (sq j).1 (sq j).2).choose_spec.2
  have he : a.1.1 * W ^ p = 1 := eq_of_sub_eq_zero <| tendsto_nhds_unique
    (((hW.pow p).const_mul _).sub tendsto_const_nhds) <| squeeze_zero_norm
      (fun j => show ‖((a.1 * (sq j).1 ^ p - 1 : RK) : K)‖ ≤ ρ ^ j from
        hρ ((pow_dvd_pow π (by omega)).trans ((hmp _).mpr (sq j).2)))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hρ1)
  have hw : a.1 * (⟨W, (s1_Om p K).mpr (IsIntegral.of_pow hp.out.pos (by
    rw [← one_mul (W ^ p), ← show (a⁻¹ : RKˣ).1.1 * a.1.1 = 1 from congrArg (·.1) a.inv_mul,
      mul_assoc, he, mul_one]; exact (s1_Om p K).mp a⁻¹.1.2))⟩ : RK) ^ p = 1 := Subtype.ext he
  obtain ⟨v, hv⟩ := (isUnit_pow_iff hp.out.ne_zero).mp (IsUnit.of_mul_eq_one_right a.1 hw)
  exact ⟨v, eq_inv_of_mul_eq_one_left (Units.ext (by change a.1 * v.1 ^ p = 1; rwa [hv]))⟩

private lemma x94 {p s : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hs : 1 ≤ s)
    {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ s)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤)
    (hiK : s1_f p K = 1) {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1)
    {H : Subgroup (s1_O p K)ˣ}
    (hHM : H ≤ (Units.map ((PadicInt.toZModPow s.succ).toMonoidHom.comp
      (q24 (p := p) (K := K)))).ker)
    (hhi : ∀ u : _ˣ, π ^ p ^ s ∣ u.1 - 1 → u ∈ H)
    (hlo : ∀ u : _ˣ, ∀ k < p ^ s - 1, ∃ h ∈ H, π ^ (k + 1) ∣ (u * h).1 - 1) :
    H = (Units.map ((PadicInt.toZModPow s.succ).toMonoidHom.comp
      (q24 (p := p) (K := K)))).ker := by
  let φ := Units.map ((PadicInt.toZModPow s.succ).toMonoidHom.comp (q24 (p := p) (K := K)))
  have : 3 ≤ p ^ s := (by have := hp.out.two_le; obtain ⟨_, rfl⟩ := hodd; omega : 3 ≤ p).trans
    (Nat.le_self_pow (by omega) p); let m := p ^ s - 1
  obtain ⟨w, hwe⟩ := x29 h0 h1 (dvd_pow_self π (by omega : m ≠ 0))
  have hsj : Function.Surjective fun c : Fin p => QuotientGroup.mk (s := H) (w⁻¹ ^ c.1) := fun q =>
    let ⟨u, hu⟩ := QuotientGroup.mk_surjective q; hu ▸ by
      obtain ⟨h, hh, hv⟩ := hlo u (m - 1) (by omega); rw [show m - 1 + 1 = m by omega] at hv
      obtain ⟨c, hc⟩ := x2a hiK h0 h1 hv; refine ⟨c, QuotientGroup.eq.mpr ?_⟩
      rw [inv_pow, inv_inv, mul_comm _ u, ← mul_inv_cancel_right (u * w ^ c.1) h, mul_right_comm u]
      exact mul_mem (hhi _ (by
        rw [show p ^ s = m + 1 by omega]; exact x4e _ (by omega) hv
          (by rw [Units.val_pow_eq_pow_val, hwe]; exact (pow_dvd_pow π (by omega)).trans (pow_mul π
            m 2 ▸ x8d _ _)) hc)) (inv_mem hh)
  choose f' hf using fun c : Fin p =>
    (Set.ext_iff.mp (cyclotomic_padic_unit_norm_eq p hodd hs K hζ hgen) _).mpr ⟨c.1, rfl⟩
  let f c := Units.map (x15 p K).symm.toRingHom.toMonoidHom (f' c)
  have hv c : ((φ (f c) : _ˣ) : ZMod (p ^ (s + 1))).val = 1 + p ^ s * c.1 := by
    change (PadicInt.toZModPow _ _).val = _
    rw [show q24 (f c).1 = (1 + p ^ s * c.1 : ℕ) from
      Subtype.ext ((hf c).trans (by push_cast; rfl)), map_natCast, ZMod.val_natCast_of_lt
      (lt_of_lt_of_le (Nat.add_lt_add_right (one_lt_pow₀ hp.out.one_lt (Nat.ne_of_gt hs)) _)
        (by rw [pow_succ, add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ c.2))]
  have : Finite (_ ⧸ H) := .of_surjective _ hsj
  have h2 : H.index ≤ p := by simpa [Subgroup.index] using Nat.card_le_card_of_surjective _ hsj
  have h3 : p ≤ φ.ker.index :=
    (Nat.card_le_card_of_injective (fun c => QuotientGroup.mk (s := φ.ker) (f c)) fun a b h =>
      Fin.ext <| by
        have e : (φ (f a))⁻¹ * φ (f b) = 1 := by simpa using (QuotientGroup.eq.mp h : φ _ = 1)
        have h' := congrArg (fun x : _ˣ => x.1.val) (eq_of_inv_mul_eq_one e)
        rw [hv a, hv b] at h'; exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos s)
          (Nat.add_left_cancel h')).trans_eq' (Nat.card_fin p)
  let a := H.relIndex φ.ker; have h1 : a * φ.ker.index = H.index := Subgroup.relIndex_mul_index hHM
  refine hHM.antisymm (Subgroup.relIndex_eq_one.mp (by_contra fun (h : a ≠ 1) => ?_))
  rcases (by omega : a = 0 ∨ 2 ≤ a) with e | e
  · exact Nat.card_pos.ne' (by
    simpa only [Subgroup.index, e, Nat.succ_eq_add_one,
      zero_mul] using h1.symm)
  · have hp0 := hp.out.pos; clear_value a; clear * - e h1 h2 h3 hp0; nlinarith
private lemma x66 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) {s : ℕ} (hs : 1 ≤ s)
    (K L : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] [Algebra K L]
    [IsScalarTower ℚ_[p] K L] [FiniteDimensional K L] [IsGalois K L]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤)
    {ξL : L} (hξ1 : IsPrimitiveRoot ξL (p ^ (s + 1)))
    (hgL : Algebra.adjoin ℚ_[p] ({ξL} : Set L) = ⊤) (hξp : ξL ^ p = algebraMap K L ζ)
    (hdL : Module.finrank K L = p) (σ : Gal(L/K))
    (hσξ : ∀ j : ℕ, (σ ^ j) ξL = algebraMap K L ((ζ ^ p ^ (s - 1)) ^ j) * ξL)
    (hnp : ∀ y : L, algebraMap K L (Algebra.norm K y) = ∏ j : ZMod p, (σ ^ j.val) y)
    (hka : ∀ {j}, 1 ≤ j → j < p → ∀ a b : K,
      Algebra.norm K (algebraMap K L a + algebraMap K L b * ξL ^ j) = a ^ p + b ^ p * ζ ^ j) :
    (∀ ϖ : K, IsUniformizer p K ϖ →
      ((∃ y : L, y ≠ 0 ∧ Algebra.norm K y = ϖ) ↔
        ∃ z : ℤ_[p],
          Algebra.norm ℚ_[p] ϖ = (p : ℚ_[p]) * (1 + (p : ℚ_[p]) ^ (s + 1) * (z : ℚ_[p])))) ∧
    (∀ c : Fin p, let ϖc : K := (1 + (c.1 : K) * (p : K)) * (1 - ζ)
      IsUniformizer p K ϖc ∧
      ((∃ y : L, y ≠ 0 ∧ Algebra.norm K y = ϖc) ↔ c = 0)) := by
  classical
  have := Module.Free.of_divisionRing ℚ_[p] K; have := Module.Free.of_divisionRing ℚ_[p] L
  have := Module.Free.of_divisionRing K L
  let t := p ^ (s - 1); have hp0 := hp.out.pos; have hp1 := hp.out.one_lt
  have hpn := hp.out.ne_zero; let d := t * (p - 1); have ht0 : 0 < t := pow_pos hp0 _
  have hp3 : 3 ≤ p := by obtain ⟨_, rfl⟩ := hodd; omega
  have hps : p * t = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
  have hsd : d + t = p ^ s := by
    dsimp [d]; rw [Nat.mul_sub_left_distrib, mul_one, mul_comm t, hps]
    exact Nat.sub_add_cancel (hps ▸ Nat.le_mul_of_pos_left t hp0)
  obtain ⟨hdK, hnK, hn0, hiK, hrK, hu0, _⟩ := w04 p hodd hs K hζ hgen
  have _ := hnK; have _ : IsGalois ℚ_[p] K := ⟨⟩
  obtain ⟨_, _, hnL, _, _, huL, _⟩ := w04 p hodd s.succ_pos L hξ1 hgL
  let RK := s1_O p K; let RL := s1_O p L
  let ζR : RK := x32 (pow_ne_zero s hpn) hζ.pow_eq_one; let π : RK := 1 - ζR
  let ζ₁ := ζR ^ t; have hζ₁ : IsPrimitiveRoot (ζ₁ : K) p := w0b hp.out hs hζ
  let ξR : RL := x32 (pow_ne_zero (s + 1) hpn) hξ1.pow_eq_one; let πL : RL := 1 - ξR
  obtain ⟨h0, h1⟩ := (q14 p K π.1).mp hu0
  obtain ⟨hL0, hL1⟩ := (q14 p L πL.1).mp huL
  let mR : RK →+* RL := x85; let nR : RL →* RK := xa6
  have hnπ : nR πL = π := Subtype.ext <| by
    change Algebra.norm K (1 - ξL) = 1 - ζ; have h := hka le_rfl hp1 1 (-1)
    rwa [map_one, map_neg, map_one, pow_one, pow_one, neg_one_mul, ← sub_eq_add_neg, one_pow,
      hodd.neg_one_pow, neg_one_mul, ← sub_eq_add_neg] at h
  have hπ : πL ∣ mR π := by
    rw [show mR π = 1 - ξR ^ p from Subtype.ext
      (by change algebraMap K L (1 - ζ) = 1 - ξL ^ p; rw [map_sub, map_one, hξp])]
    exact (one_pow p : (1 : RL) ^ p = 1) ▸ sub_dvd_pow_sub_pow (1 : RL) ξR p
  let nU := Units.map nR; let H := nU.range; obtain ⟨u0, hup⟩ := x75 h0 h1; rw [hrK] at hup
  have hKp (v : RKˣ) : v ^ p ∈ H := ⟨Units.map mR.toMonoidHom v, Units.ext (Subtype.ext (by
      rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
      exact (Algebra.norm_algebraMap v.1.1).trans (by rw [hdL])))⟩
  have hmp r {x : RK} : π ^ (d + r) ∣ x ↔ (p : RK) * π ^ r ∣ x := by
    rw [pow_add, hup, mul_assoc]; exact ⟨fun ⟨c, e⟩ => ⟨↑u0⁻¹ * c, by
      rw [e, ← mul_assoc _ _ c, mul_right_comm (u0 : RK), u0.mul_inv, one_mul]⟩,
      fun ⟨c, e⟩ => ⟨u0 * c, by rw [e, mul_comm (u0 : RK), mul_assoc]⟩⟩
  have hsub {r} (hr : 1 ≤ r) (x : RK) (hx : π ^ r ∣ x) :
      π ^ (d + r + 1) ∣ (1 + x) ^ p - (1 + p * x + x ^ p) :=
    (hmp (r + 1)).mpr <| (mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega)).trans
      (pow_mul π r 2 ▸ pow_dvd_pow_of_dvd hx 2))).trans (x8c hodd x)
  have hhi (u : RKˣ) (hu : π ^ p ^ s ∣ u.1 - 1) : u ∈ H := by
    obtain ⟨q, hq⟩ := (hmp t).mp (hsd.symm ▸ hu); let y := -(π ^ t * q)
    have hy : π ^ t ∣ y := ⟨-q, by dsimp [y]; ring⟩
    obtain ⟨v0, hv0⟩ := x29 hL0 hL1 (dvd_mul_left πL (mR y)); let u' := u * nU v0
    have hu' : (p : RK) * π ^ (t + 1) ∣ u'.1 - 1 := (hmp _).mp <| by
      rw [← add_assoc, hsd]; refine x4e (n := p ^ s) (p * y) (Nat.one_le_pow _ _ hp0) hu ?_
        ⟨0, by rw [hq, mul_zero]; dsimp only [y]; ring⟩
      rw [show (nU v0).1 = (1 + y) ^ p - y ^ p + y ^ p * π from Subtype.ext (by
        have h := hka le_rfl hp1 (1 + y.1) (-y.1); rw [hodd.neg_pow, pow_one] at h
        have hv : (v0.1 : L) = algebraMap K L (1 + y.1) + algebraMap K L (-y.1) * ξL := by
          rw [show (v0.1 : L) = (1 + mR y * πL : RL).1 from congrArg (·.1) hv0]
          change (1 : L) + algebraMap K L y.1 * (1 - ξL) = _; push_cast; ring
        exact (congrArg (Algebra.norm K) hv).trans (h.trans (by
          change _ = (1 + y.1) ^ p - y.1 ^ p + y.1 ^ p * (1 - ζ); ring)))]
      have h2 : π ^ (p ^ s + 1) ∣ y ^ p * π := by
        rw [← hps, mul_comm p t, pow_succ, pow_mul]
        exact mul_dvd_mul_right (pow_dvd_pow_of_dvd hy p) π
      convert dvd_add (hsd ▸ hsub ht0 y hy) h2 using 1; ring
    obtain ⟨v, huv⟩ := x79 hodd (hps.trans hsd.symm) u0 hup hmp hu'
    rw [← mul_inv_cancel_right u (nU v0)]; change u' * _ ∈ H
    rw [huv]; exact mul_mem (inv_mem (hKp v)) (inv_mem ⟨v0, rfl⟩)
  have hlo (u : RKˣ) : ∀ k < p ^ s - 1, ∃ h ∈ H, π ^ (k + 1) ∣ (u * h).1 - 1 :=
    Nat.rec (fun _ => ⟨u⁻¹ ^ p, hKp u⁻¹, (pow_one π).symm ▸ (q0d.mp <| by
      have _ := x77 h0 h1
      obtain ⟨c, hc⟩ := x2a hiK h0 h1 (n := 0) (x := -(u⁻¹).1)
        ⟨-(u⁻¹).1, by rw [pow_zero, one_mul]⟩
      have e : Ideal.Quotient.mk (.span {π}) (u⁻¹).1 = ZMod.castHom dvd_rfl _ (c.1 : ZMod p) := by
        rw [map_natCast, ← neg_add_eq_zero, ← map_neg,
          ← map_natCast (Ideal.Quotient.mk (.span {π})),
          ← map_add]; exact q0d.mpr (by rwa [pow_zero, mul_one, pow_one] at hc)
      rw [show u * u⁻¹ ^ p = u⁻¹ ^ (p - 1) by
        rw [← mul_inv_cancel_left u (u⁻¹ ^ (p - 1)), ← pow_succ', Nat.sub_add_cancel hp.out.one_le],
        Units.val_pow_eq_pow_val, map_sub, map_one, map_pow, e, ← map_pow,
        ZMod.pow_card_sub_one_eq_one fun h =>
          (q38 h0 h1).mp u⁻¹.isUnit (q0d.mp (by rw [e, h, map_zero])),
        map_one, sub_self])⟩) fun k ih hk => by
      let n := k + 1; obtain ⟨h, hh, hv⟩ := ih (by omega); let r := n / p
      obtain ⟨c, hc⟩ := x2a hiK h0 h1 hv; have hna : p * r + n % p = n := Nat.div_add_mod n p
      have hdg : n + 1 ≤ d + r := by
        have h2 := Nat.mod_lt n hp0
        have hrt : r + 1 ≤ t := Nat.lt_of_mul_lt_mul_left (a := p)
          (lt_of_le_of_lt (Nat.mul_div_le n p) (by dsimp only [n]; clear * - hk hps; omega))
        rcases hrt.eq_or_lt with hr1 | hr1
        · dsimp only [n] at hna h2 ⊢; clear_value r d; clear * - hr1 hk hsd hps hna h2; omega
        · have h1 := Nat.mul_le_mul_right (p - 1) (show r + 2 ≤ t from hr1)
          have h3 := Nat.le_mul_of_pos_left r hp0
          have h4 : (r + 2) * (p - 1) + r = p * r + 2 * p - 2 := by
            rw [Nat.mul_sub_left_distrib, mul_one, add_mul, mul_comm r p]
            clear_value r; clear * - h3 hp3; omega
          dsimp only [d, n] at h1 h2 hna ⊢; clear_value r; clear * - h1 h2 h4 hna hp3; omega
      suffices ∃ v : RLˣ, π ^ (n + 1) ∣ nR v.1 - (1 + c.1 * π ^ n) from let ⟨v, hvn⟩ := this
        ⟨h * nU v, mul_mem hh ⟨v, rfl⟩, mul_assoc u h _ ▸ x4e _ k.succ_pos hv hvn hc⟩
      rcases eq_or_ne r 0 with hr0 | hr0
      · let f := 1 + C (c.1 : ℤ_[p]) * (1 - X) ^ n
        obtain ⟨v, hv1⟩ := x29 hL0 hL1
          (dvd_mul_of_dvd_right (dvd_pow_self πL k.succ_ne_zero) (c.1 : RL))
        obtain ⟨q, hq⟩ := x86 h0 h1 hζ₁
          ((one_pow t : (1 : RK) ^ t = 1) ▸ sub_dvd_pow_sub_pow (1 : RK) ζR t) f le_rfl
        have he := congrArg (fun g => (g.map mR).eval ξR)
          (xa1 (x38 (T := RK) hζ₁) (f.map q1e))
        rw [expand_eq_comp_X_pow, Polynomial.map_comp, Polynomial.map_pow, map_X, eval_comp,
          eval_pow, eval_X, show ξR ^ p = mR ζR from Subtype.ext hξp, eval_map, eval₂_at_apply,
          ← coe_mapRingHom mR, map_prod, eval_prod] at he
        have hnv : nR v.1 = _ := Subtype.ext ((algebraMap K L).injective <| by
          change algebraMap K L (Algebra.norm K v.1.1) = (mR _).1
          rw [hnp, he, SubmonoidClass.coe_finsetProd]; refine prod_congr rfl fun j _ => Eq.trans
            (b := 1 + (c.1 : L) * (1 - algebraMap K L ((ζ ^ t) ^ j.val) * ξL) ^ n)
            (by rw [congrArg (·.1) hv1]; change (σ ^ j.val) (1 + (c.1 : L) * (1 - ξL) ^ n) = _
                rw [map_add, map_one, map_mul, map_natCast, map_pow, map_sub, map_one, hσξ])
            (by simp [coe_mapRingHom, f, n, mR, x85, ζR, ζ₁, ξR, x32]))
        exact ⟨v, ((pow_dvd_pow _ (hr0 ▸ hdg)).trans (hup ▸ dvd_mul_left _ _)).trans ⟨q.eval ζR, by
          rw [hnv]; simpa [f, π] using congrArg (·.eval ζR) hq⟩⟩
      · let D := π ^ (p * r); let P z := ∃ v : RLˣ, π ^ (n + 1) ∣ nR v.1 - (1 + D * z)
        have hD : π ^ (n + 1) ∣ D * D := pow_add π _ _ ▸ pow_dvd_pow π (by
          have h1 := Nat.mod_lt n hp0; have h2 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hr0)
          dsimp only [n] at h1 hna ⊢; clear_value r; clear * - h1 h2 hna; omega)
        have halg (x y a b u q1 q2 w m : RK)
            (e1 : x - (1 + u * a) = m * q1) (e2 : y - (1 + u * b) = m * q2) (ew : u * u = m * w) :
            x * y - (1 + u * (a + b)) = m * (q1 * y + q2 * (1 + u * a) + w * (a * b)) := by
          calc x * y - (1 + u * (a + b)) = (x - (1 + u * a)) * y +
              (1 + u * a) * (y - (1 + u * b)) + u * u * (a * b) := by ring
            _ = _ := by rw [e1, e2, ew]; ring
        have hadd {a b} : P a → P b → P (a + b) := fun ⟨v, q, e⟩ ⟨v', q', e'⟩ =>
          let ⟨w, hw⟩ := hD; ⟨v * v', _, show nR (v.1 * v'.1) - _ = _ from
            (congrArg (· - _) (map_mul nR v.1 v'.1)).trans (halg _ _ _ _ _ _ _ _ _ e e' hw)⟩
        have hpz : P 0 := ⟨1, 0, by
          rw [Units.val_one, map_one, mul_zero, add_zero, sub_self, mul_zero]⟩
        have hnat {z} (hz : P z) : ∀ l : ℕ, P (l * z) :=
          Nat.rec (by rwa [Nat.cast_zero, zero_mul]) fun l ih => by
            rw [Nat.cast_succ, add_one_mul]; exact hadd ih hz
        have hmon {j} (hj : j < p) : P ((-1) ^ j * ζR ^ j) := by
          let x : RK := (-1) ^ j * π ^ r; have hx : π ^ r ∣ x := dvd_mul_left _ _
          obtain ⟨v, hv1⟩ := x29 hL0 hL1 (y := mR x * ξR ^ j) (by
            rw [map_mul, map_pow, map_pow]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hπ hr0) _) _)
          refine ⟨v, ?_⟩; rcases eq_or_ne j 0 with rfl | _
          · rw [show nR v.1 = (1 + x) ^ p from Subtype.ext (by
                rw [hv1, pow_zero, mul_one, ← map_one mR, ← map_add]
                exact (Algebra.norm_algebraMap (1 + x).1).trans (by rw [hdL]; rfl)),
              show D * _ = x ^ p by
                simp only [D, x, pow_zero, one_mul, mul_one, ← pow_mul,
                  mul_comm p r]]
            convert dvd_add ((pow_dvd_pow _ (by omega)).trans (hsub (Nat.pos_of_ne_zero hr0) x hx))
              ((pow_dvd_pow _ hdg).trans ((hmp r).mpr (mul_dvd_mul_left _ hx))) using 1; ring
          · refine ⟨0, ?_⟩; rw [mul_zero, sub_eq_zero, hv1, ← map_one mR]; refine Subtype.ext ?_
            refine (hka (by omega) hj 1 x.1).trans ?_
            change 1 ^ p + ((-1 : K) ^ j * π.1 ^ r) ^ p * _ = 1 + π.1 ^ (p * r) * ((-1) ^ j * ζ ^ j)
            rw [one_pow, mul_pow, pow_right_comm (-1 : K), hodd.neg_one_pow, ← pow_mul, mul_comm r]
            ring
        rw [show (c.1 : RK) * π ^ n = D * (c.1 * π ^ (n % p)) by
          nth_rw 1 [← hna]; rw [pow_add, mul_left_comm]]; change P _
        rw [show π = -1 * ζR + 1 by ring, add_pow, mul_sum]
        refine sum_induction _ P (fun _ _ => hadd) hpz fun j hj => ?_
        rw [one_pow, mul_one, mul_pow, mul_comm (_ * _), ← mul_assoc, ← Nat.cast_mul]
        exact hnat (hmon (by have := mem_range.mp hj; have := Nat.mod_lt n hp0; omega)) _
  let φ := Units.map ((PadicInt.toZModPow s.succ).toMonoidHom.comp (q24 (p := p) (K := K)))
  let M := φ.ker; have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hpn
  have hHM : H ≤ M := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨z, hz⟩ := (Set.ext_iff.mp (cyclotomic_padic_unit_norm_eq p hodd s.succ_pos L hξ1
      hgL) _).mp ⟨Units.map (x15 p L).toRingHom.toMonoidHom v, rfl⟩
    exact s2_ker.mpr ⟨z, (Algebra.norm_norm (S := K) (a := (v : L))).trans hz⟩
  have hHMe := x94 hodd hs hζ hgen hiK h0 h1 hHM hhi hlo
  have hI ϖ (hϖ : IsUniformizer p K ϖ) : (∃ y : L, y ≠ 0 ∧ Algebra.norm K y = ϖ) ↔
      ∃ z : ℤ_[p], Algebra.norm ℚ_[p] ϖ = p * (1 + (p : ℚ_[p]) ^ (s + 1) * z) := by
    obtain ⟨a0, a1⟩ := (q14 p K ϖ).mp hϖ
    refine ⟨fun ⟨y, hy0, hy⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
    · obtain ⟨v, hv⟩ := x59 hL0 hL1 hy0
      obtain ⟨u1, uv⟩ := (x08 p K _).mp (nU v).isUnit
      have he : Algebra.norm K πL.1 = π.1 := congrArg (·.1) hnπ
      have hπn : ∀ k : ℤ, Algebra.norm K (πL.1 ^ k) = π.1 ^ k
        | (k : ℕ) => by rw [zpow_natCast, zpow_natCast, map_pow, he]
        | .negSucc n => by
            have hK0 := pow_ne_zero (n + 1) h0; rw [zpow_negSucc, zpow_negSucc]
            exact mul_left_cancel₀ hK0 (by rw [mul_inv_cancel₀ hK0, ← he, ← map_pow, ← map_mul,
              mul_inv_cancel₀ (pow_ne_zero _ hL0), map_one])
      rw [← hy, hv, map_mul, hπn, show Algebra.norm K v.1.1 = (nU v).1.1 from rfl,
        nV_m p K u1 (zpow_ne_zero _ h0), uv, zero_add, x9d h0 h1] at a1
      obtain ⟨z, hz⟩ := s2_ker.mp (hHM ⟨v, rfl⟩); have hnL' : Algebra.norm ℚ_[p] πL.1 = p := hnL
      refine ⟨z, by rw [← hy, Algebra.norm_norm (S := K), hv, a1, zpow_one, map_mul, hnL',
        mul_comm, ← Algebra.norm_norm (S := K), show Algebra.norm K v.1.1 = (nU v).1.1 from rfl,
        hz]⟩
    · obtain ⟨u, hu⟩ := x59 h0 h1 a0; rw [a1, zpow_one] at hu
      have hnπ' : Algebra.norm ℚ_[p] π.1 = p := hn0; obtain ⟨v, hv⟩ : u ∈ H := hHMe ▸ s2_ker.mpr
        ⟨z, mul_left_cancel₀ hpQ (by rw [← hnπ', ← map_mul, mul_comm π.1, ← hu, hz, hnπ'])⟩
      exact ⟨v * πL.1, mul_ne_zero ((x08 p L _).mp v.isUnit).1 hL0, by
        rw [map_mul, show Algebra.norm K v.1.1 = u.1.1 from congrArg (·.1.1) hv,
          show Algebra.norm K πL.1 = π.1 from congrArg (·.1) hnπ, ← hu]⟩
  refine ⟨hI, fun c => ?_⟩
  let zc : ℤ_[p] := 1 + p ^ 1 * c.1; let zI := q1e (p := p) (K := K)
  have hK : 1 + (c.1 : K) * p = zI zc := by simp [zI, zc, q1e, mul_comm]
  obtain ⟨a0, av⟩ := (x08 p K _).mp
    ((x9e le_rfl (c.1 : ℤ_[p])).map zI)
  have hu := (q14 p K ((1 + (c.1 : K) * p) * π.1)).mpr
    ⟨mul_ne_zero (hK ▸ a0) h0, by rw [hK, nV_m p K a0 h0, av, h1, zero_add]⟩
  have hnπ0 : Algebra.norm ℚ_[p] π.1 = p := hn0
  refine ⟨hu, (hI _ hu).trans ⟨fun ⟨z, hz⟩ => Fin.ext <| by_contra fun (hc : c.1 ≠ 0) =>
    Nat.not_dvd_of_pos_of_lt (by omega) c.2 <| (ZMod.natCast_eq_zero_iff c.1 p).mp <| by
      rw [map_mul, hnπ0, mul_comm _ (p : ℚ_[p]), mul_right_inj' hpQ, hK,
        show (zI zc : K) = algebraMap ℚ_[p] K zc from rfl, Algebra.norm_algebraMap, hdK] at hz
      have hd : (p : ℤ_[p]) ^ s * p ∣ p ^ s * c.1 := pow_succ (p : ℤ_[p]) s ▸ by
        have h1 : (p : ℤ_[p]) ^ (s + 1) ∣ zc ^ d - 1 :=
          ⟨z, Subtype.ext (by push_cast; exact sub_eq_of_eq_add' hz)⟩
        convert dvd_sub (add_comm 1 s ▸ s2_tot hodd hs le_rfl (c.1 : ℤ_[p])) h1 using 1
        rw [Nat.add_sub_cancel]; dsimp only [zc, d, t]; ring
      simpa using x25.mpr
        ((mul_dvd_mul_iff_left (pow_ne_zero s (Nat.cast_ne_zero.mpr hpn))).mp hd),
    fun h => h ▸ ⟨0, by simp [π, ζR, x32, hn0]⟩⟩⟩

/-- Uniformizer norm dichotomy for `L = K(ζ_{p^{s+1}})` over `K = ℚ_[p](ζ_{p^s})` (`Odd p`). -/
theorem cyclotomic_uniformizer_norm_dichotomy (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤)
    {ξ : AlgebraicClosure K} (hξ : ξ ^ p = algebraMap K (AlgebraicClosure K) ζ) :
    (∀ ϖ : K, IsUniformizer p K ϖ →
      ((∃ y : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
          y ≠ 0 ∧ Algebra.norm K y = ϖ) ↔
        ∃ z : ℤ_[p],
          Algebra.norm ℚ_[p] ϖ = (p : ℚ_[p]) * (1 + (p : ℚ_[p]) ^ (s + 1) * (z : ℚ_[p])))) ∧
    (∀ c : Fin p, let ϖc : K := (1 + (c.1 : K) * (p : K)) * (1 - ζ)
      IsUniformizer p K ϖc ∧
      ((∃ y : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
          y ≠ 0 ∧ Algebra.norm K y = ϖc) ↔ c = 0)) := by
  classical
  let L := IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)); let t := p ^ (s - 1)
  have hp0 := hp.out.pos; have hp1 := hp.out.one_lt; have hpn := hp.out.ne_zero
  let d := t * (p - 1); have ht0 : 0 < t := by positivity
  have hp3 : 3 ≤ p := by obtain ⟨_, rfl⟩ := hodd; omega
  have hps : p * t = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
  have hsd : d + t = p ^ s := by
    dsimp [d]; rw [Nat.mul_sub_left_distrib, mul_one, mul_comm t, hps]
    exact Nat.sub_add_cancel (hps ▸ Nat.le_mul_of_pos_left t hp0)
  obtain ⟨hdK, hnK, hn0, hiK, hrK, hu0, _⟩ := w04 p hodd hs K hζ hgen
  have _ := hnK; have _ : IsGalois ℚ_[p] K := ⟨⟩
  have _ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let ξL : L := ⟨ξ, IntermediateField.mem_adjoin_simple_self K ξ⟩
  have hξp : ξL ^ p = algebraMap K L ζ := Subtype.ext hξ
  have hpr {A : Type _} [Field A] [Algebra K A] {y : A} (hy : y ^ p = algebraMap K A ζ) :
      IsPrimitiveRoot y (p ^ (s + 1)) :=
    x26 hp.out (by rw [pow_succ', pow_mul, hy, ← map_pow, hζ.pow_eq_one, map_one])
      fun h => (Nat.pow_lt_pow_right hp1 (by omega : s - 1 < s)).not_ge <| Nat.le_of_dvd ht0 <|
        hζ.dvd_of_pow_eq_one _ <| (algebraMap K A).injective <| by
          rw [map_pow, ← hy, ← pow_mul, hps, h, map_one]
  have hξ1 := hpr hξp; let ζ₁ := ζ ^ t; have hζ₁ := w0b hp.out hs hζ
  obtain ⟨hdL, hnmL, σ, _, hσp⟩ := q21 hp.out hζ₁ (fun _ hy => (hdK ▸
    x4a p hodd s.succ_pos K (hpr (A := K) (by simpa using hy))).not_gt
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp1 (by omega)) (by omega))) hξ
  have : FiniteDimensional K L := .of_finrank_pos (hdL ▸ hp0); have _ := hnmL
  have : IsGalois K L := ⟨⟩; let aL := ((algebraMap K L).comp (algebraMap ℚ_[p] K)).toAlgebra
  let _ := @Algebra.toModule ℚ_[p] L _ _ aL; have _ := @IsScalarTower.of_algebraMap_eq ℚ_[p] K L
    _ _ _ _ _ aL fun _ => rfl; have _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K L
  have hgL : Algebra.adjoin ℚ_[p] ({ξL} : Set L) = ⊤ := by
    let F := IntermediateField.adjoin ℚ_[p] ({ξL} : Set L)
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral ξL).isAlgebraic]
    refine top_unique fun x _ => show x ∈ F.toSubalgebra.toSubmodule from
      Submodule.eq_top_of_finrank_eq
        ((Submodule.finrank_le F.toSubalgebra.toSubmodule).antisymm ?_) ▸ Submodule.mem_top
    have := Module.Free.of_divisionRing ℚ_[p] K; have := Module.Free.of_divisionRing K L
    rw [← Module.finrank_mul_finrank ℚ_[p] K L, hdK, show Module.finrank K L = p from hdL,
      mul_comm _ p, ← mul_assoc, hps]
    exact x4a p hodd s.succ_pos F
      (x38 (T := F.toSubring) (x := ⟨ξL, IntermediateField.mem_adjoin_simple_self _ _⟩) hξ1)
  obtain ⟨_, _, hnL, _, _, huL, _⟩ := w04 p hodd s.succ_pos L hξ1 hgL
  have hσξ j : (σ ^ j) ξL = algebraMap K L (ζ₁ ^ j) * ξL := Subtype.ext (congrArg (·.1) (hσp j))
  have hnp y : algebraMap K L (Algebra.norm K y) = ∏ j : ZMod p, (σ ^ j.val) y :=
    (Algebra.norm_eq_prod_automorphisms K y).trans (Equiv.prod_comp (.ofBijective _
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => ZMod.val_injective p <|
        hζ₁.injOn_pow (mem_range.mpr i.val_lt) (mem_range.mpr j.val_lt) <| (algebraMap K
          L).injective <| mul_right_cancel₀ (hξ1.ne_zero (by positivity)) ((hσξ _).symm.trans
          ((congrArg (· ξL) h).trans (hσξ _))), by
        rw [ZMod.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdL]⟩)) _).symm
  have hka {j} (h1 : 1 ≤ j) (hj : j < p) (a b : K) :
      Algebra.norm K (algebraMap K L a + algebraMap K L b * ξL ^ j) = a ^ p + b ^ p * ζ ^ j :=
    (algebraMap K L).injective <| by
      have hL := (hζ₁.pow_of_coprime j (hp.out.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt h1 hj)).symm).map_of_injective (algebraMap K L).injective
      rw [hnp, map_add, map_mul, map_pow, map_pow, map_pow _ ζ, ← hξp, pow_right_comm ξL,
        ← mul_pow, hL.pow_add_pow_eq_prod_add_mul (algebraMap K L a) (algebraMap K L b * ξL ^ j)
          hodd, x9f hp0 hL, prod_image fun _ x _ y => hL.injOn_pow x y,
        ← Fin.prod_univ_eq_prod_range, x43 fun i => (σ ^ i) _]
      exact prod_congr rfl fun i _ => by
        simp only [ζ₁, map_add, map_mul, map_pow, hσξ, ← pow_mul]
        rw [(σ ^ i.1).commutes, (σ ^ i.1).commutes]; ring
  exact x66 p hodd hs K L hζ hgen hξ1 hgL hξp hdL σ hσξ hnp hka

end CyclotomicUnitNorms
private lemma q2c (p n : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    (p : ℤ_[p]) ^ n ∣ (a - b) ↔ PadicInt.toZModPow n a = PadicInt.toZModPow n b := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub, sub_eq_zero]
private lemma x19 {p k n : ℕ} [Fact p.Prime] {d : ℝ} {a b : ℤ_[p]}
    (hn : (p : ℝ) ^ (-(n : ℤ)) < d) (hk : n ≤ k) (h : (p : ℤ_[p]) ^ k ∣ (a - b)) : dist a b < d :=
  (dist_eq_norm a b).symm ▸
    ((q13 p n _).mp (dvd_trans (pow_dvd_pow _ hk) h)).trans_lt hn
private lemma x3b {G : Type*} [Group G] {s : Set G} {p : G → Prop}
    (hmem : ∀ x ∈ s, p x) (hone : p 1)
    (hconj : ∀ g x, x ∈ Subgroup.normalClosure s → p x → p (g * x * g⁻¹))
    (hmul : ∀ x y, x ∈ Subgroup.normalClosure s → y ∈ Subgroup.normalClosure s →
      p x → p y → p (x * y))
    (hinv : ∀ x, x ∈ Subgroup.normalClosure s → p x → p x⁻¹)
    {z : G} (hz : z ∈ Subgroup.normalClosure s) : p z :=
  let H : Subgroup G := ⟨⟨⟨{w | w ∈ Subgroup.normalClosure s ∧ p w},
    fun a b => ⟨mul_mem a.1 b.1, hmul _ _ a.1 b.1 a.2 b.2⟩⟩, ⟨one_mem _, hone⟩⟩,
    fun a => ⟨inv_mem a.1, hinv _ a.1 a.2⟩⟩
  have : H.Normal :=
    ⟨fun _ h g => ⟨Subgroup.Normal.conj_mem inferInstance _ h.1 g, hconj g _ h.1 h.2⟩⟩
  ((Subgroup.normalClosure_le_normal fun _ h =>
    ⟨Subgroup.subset_normalClosure h, hmem _ h⟩ : _ ≤ H) hz).2
private lemma x05 {M : Type*} [CommMonoid M] {ζ : M} {n a b : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (ha : a < n) (hb : b < n) (h : ζ ^ a = ζ ^ b) : a = b :=
  hζ.injOn_pow (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) h

section ArithmeticObstruction

open QuotientGroup
open Subtype (ext)
open Nat (card)
open Fin (snoc init)
open Set (range)
open Subgroup (closure center mem_center_iff subset_closure closure_le)
open Module (finrank finite_of_finrank_pos finrank_mul_finrank)
open Multiplicative hiding ext
open Polynomial hiding ext
open IntermediateField hiding ext
open PadicInt hiding ext
open AlgEquiv hiding ext
open ZMod hiding card smul_mem
open IsGalois hiding mk normalClosure
open IsAlgClosed hiding mk

section Helpers

variable {p : ℕ} [hp : Fact p.Prime] {K F R : Type*} [Field K] [Field F] [Field R]
  [Algebra K F] [Algebra K R] [Algebra F R]
private lemma w17 {a b : R} {L : IntermediateField K R} (ha : a ∈ L) (hb : b ∈ L) :
    adjoin K {a, b} ≤ L := by
  rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨ha, hb⟩
private lemma x74 {L E : IntermediateField K R} {σ : E ≃ₐ[K] E}
    (h : L ≤ (FixedBy.intermediateField K E σ).map E.val) {x : E} (hx : (x : R) ∈ L) : σ x = x :=
  let ⟨z, hz, e⟩ := h hx; (ext e : z = x) ▸ hz
private lemma x71 {A B : IntermediateField K R} (h : A ≤ B) (hA : A = ⊥) (g : B ≃ₐ[K] B) :
    g ∈ (inclusion h).fieldRange.fixingSubgroup := by
  rintro ⟨_, z, rfl⟩; obtain ⟨a, e⟩ := mem_bot.mp (hA.le z.2)
  exact (congrArg g (ext e : algebraMap K B a = ⟨z.1, h z.2⟩).symm).trans
    ((g.commutes a).trans (ext e))
private lemma x21 {A B : IntermediateField K R} [FiniteDimensional K A] (h : A ≤ B) :
    IsOpen ((inclusion h).fieldRange.fixingSubgroup : Set (B ≃ₐ[K] B)) :=
  have : FiniteDimensional K (inclusion h).fieldRange :=
    (ofInjectiveField (inclusion h)).toLinearEquiv.finiteDimensional
  (inclusion h).fieldRange.fixingSubgroup_isOpen
private lemma x49 {A B : IntermediateField K R} [Normal K A] [Algebra A B]
    [IsScalarTower K A B] (h : ∀ y : A, (algebraMap A B y : R) = y) (g : B ≃ₐ[K] B) (x : A) :
    (g.restrictNormal A x : R) = g (algebraMap A B x) :=
  (h _).symm.trans (congrArg (·.1) (g.restrictNormal_commutes A x))
private def q3a [IsScalarTower K F R] (A : IntermediateField F R)
    (B : IntermediateField K R) (h : A.restrictScalars K = B) : A ≃ₐ[K] B :=
  ⟨⟨fun x => ⟨x.1, h ▸ x.2⟩, fun x => ⟨x.1, h.symm ▸ x.2⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

omit hp in
private lemma x22 {u v : R} (h : v ^ p = u) :
    (adjoin (adjoin F ({u} : Set R)) ({v} : Set R)).restrictScalars F = adjoin F ({v} : Set R) := by
  rw [restrictScalars_adjoin_eq_sup, sup_eq_right, adjoin_le_iff, Set.singleton_subset_iff, ← h]
  exact pow_mem (mem_adjoin_simple_self F v) p
private lemma pr_15 {N : ℕ} [NeZero N] {M : Type*} [CommMonoid M] {z : M} (hz : z ^ N = 1)
    (k : ℕ) : z ^ (k : ZMod N).val = z ^ k := by
  rw [val_natCast]; conv_rhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, hz, one_pow]
  exact (mul_one _).symm
private lemma q27 {N : ℕ} [NeZero N] {M : Type*} [CommMonoid M] {z : M}
    (hz : IsPrimitiveRoot z N) {a b : ZMod N} (h : z ^ a.val = z ^ b.val) : a = b :=
  val_injective N (x05 hz a.val_lt b.val_lt h)
private lemma w03 {a : K} (ha : a ≠ 0) : algebraMap K F a ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap K F).injective).mpr ha
private lemma x18 {a : K} (ha : a ≠ 0) {z : F} (hz : z ^ p = algebraMap K F a) : z ≠ 0 :=
  fun h => w03 ha (by rw [← hz, h, zero_pow hp.out.ne_zero])
private lemma x58 {u : Kˣ} {c : K} (hc : c ^ p = u) :
    (mk u : Kˣ ⧸ kthPowerSubgroup p K) = 1 :=
  (eq_one_iff _).mpr ⟨Units.mk0 c fun h => u.ne_zero (by rw [← hc, h, zero_pow hp.out.ne_zero]),
    Units.ext hc⟩
private lemma x83 (x : Kˣ ⧸ kthPowerSubgroup p K) : x ^ p = 1 :=
  let ⟨_, h⟩ := mk_surjective x; h ▸ x58 rfl
private lemma x37 (u : Multiplicative (ZMod p)) : u ^ p = 1 :=
  show ofAdd (p • toAdd u) = 1 by simp
private noncomputable def x73 {r : K} (hζ : IsPrimitiveRoot r p) {z : F} (hz : z ≠ 0)
    {c : K} (hc : z ^ p = algebraMap K F c) : {l : (F ≃ₐ[K] F) →* Multiplicative (ZMod p) //
      ∀ g, g z = algebraMap K F (r ^ (toAdd (l g)).val) * z} := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have act (g : F ≃ₐ[K] F) : ∃ k : ZMod p, g z = algebraMap K F (r ^ k.val) * z :=
    let ⟨k, _, h⟩ := (hζ.map_of_injective (algebraMap K F).injective).eq_pow_of_pow_eq_one
      (show (g z * z⁻¹) ^ p = 1 by
        rw [mul_pow, ← map_pow, hc, g.commutes, ← hc, inv_pow, mul_inv_cancel₀ (pow_ne_zero p hz)])
    ⟨k, by rw [pr_15 hζ.pow_eq_one, map_pow, h, inv_mul_cancel_right₀ hz]⟩
  let fn g := (act g).choose; have sp g := (act g).choose_spec
  have inj {a b : ZMod p} (h : algebraMap K F (r ^ a.val) * z = algebraMap K F (r ^ b.val) * z) :=
    congrArg ofAdd (q27 hζ ((algebraMap K F).injective (mul_right_cancel₀ hz h)))
  refine ⟨⟨⟨fun g => ofAdd (fn g), inj ((sp 1).symm.trans (by simp))⟩, fun g t =>
    ofAdd_add (fn g) (fn t) ▸ inj ((sp (g * t)).symm.trans ?_)⟩, sp⟩
  change g (t z) = _; rw [sp t, map_mul, g.commutes, sp g, ← mul_assoc, ← map_mul, ← pow_add,
    ← pr_15 hζ.pow_eq_one (_ + _), add_comm]; simp [fn]
private lemma w02 {z : F} (hζ : IsPrimitiveRoot z p) {a b : F} (hb : b ≠ 0)
    (ha : ∀ y : F, y ^ p ≠ a) {w : R} (hw : w ^ p = algebraMap F R a)
    (y : adjoin F ({w} : Set R)) (hy : y ^ p = algebraMap F _ b) :
    ∃ r < p, ∃ c : F, c ^ p = b * a ^ r := by
  obtain ⟨hd, _, g, hgs, _⟩ := q21 hp.out hζ ha hw
  let L := adjoin F ({w} : Set R); have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ := finite_of_finrank_pos (hd ▸ hp.out.pos)
  let wL : L := ⟨w, mem_adjoin_simple_self F w⟩; let H := Subgroup.zpowers g
  let l := x73 hζ (x18 hb hy) hy; let r := (-toAdd (l.1 g)).val
  have hwσ : g wL = algebraMap F L z * wL := ext (congrArg (·.1) hgs)
  have hf : y * wL ^ r ∈ fixedField H := fun ⟨_, hg⟩ => Subgroup.zpowers_le.mpr
    (show g ∈ MulAction.stabilizer (L ≃ₐ[F] L) (y * wL ^ r) from show g (y * wL ^ r) = _ by
      rw [map_mul, map_pow, l.2 g, hwσ, mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul, ← pow_add,
        ← pr_15 hζ.pow_eq_one (_ + r)]; simp [r]) hg
  have := Module.Free.of_divisionRing F (fixedField H)
  have := Module.Free.of_divisionRing (fixedField H) L
  have hb0 : fixedField H = ⊥ := IntermediateField.finrank_eq_one_iff.mp <|
    (hp.out.eq_one_or_self_of_dvd _
      ⟨_, ((finrank_mul_finrank F (fixedField H) L).trans hd).symm⟩).resolve_right fun he =>
      hζ.ne_one hp.out.one_lt <| (algebraMap F R).injective <| mul_right_cancel₀
        (x18 (fun h => ha 0 (by simp [h, hp.out.ne_zero])) hw) <| by
        have h1 := ((Submodule.eq_top_of_finrank_eq (he.trans hd.symm) :
          (fixedField H).toSubalgebra.toSubmodule = ⊤).ge trivial : wL ∈ fixedField H)
          ⟨g, Subgroup.mem_zpowers g⟩
        simpa only [map_one, one_mul] using (congrArg (·.1) hgs).symm.trans (congrArg (·.1) h1)
  obtain ⟨c, hc⟩ := mem_bot.mp (hb0.le hf)
  exact ⟨r, val_lt _, c, (algebraMap F L).injective <| by
    rw [map_pow, hc, mul_pow, hy, ← pow_mul, mul_comm r, pow_mul,
      (ext hw : wL ^ p = algebraMap F L a), map_mul, map_pow]⟩
private lemma s3_norm (hodd : Odd p) {a : F} (ha : ∀ y : F, y ^ p ≠ a) {w : R}
    (hw : w ^ p = algebraMap F R a) :
    Algebra.norm F (⟨w, mem_adjoin_simple_self F w⟩ : adjoin F ({w} : Set R)) = a := by
  have := Module.Free.of_divisionRing F (adjoin F ({w} : Set R))
  have hae : aeval w (X ^ p - C a : F[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hw, sub_self]
  have hi : IsIntegral F w := ⟨X ^ p - C a, monic_X_pow_sub_C a hp.out.ne_zero, hae⟩
  have hm := (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp.out ha)
    hae (monic_X_pow_sub_C a hp.out.ne_zero)).symm
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi)
  rw [← minpoly.algHom_eq (adjoin F ({w} : Set R)).val Subtype.val_injective,
    adjoin.powerBasis_gen hi, adjoin.powerBasis_dim, hm, natDegree_X_pow_sub_C,
    hodd.neg_one_pow] at hn
  change Algebra.norm F (⟨w, mem_adjoin_simple_self F w⟩ : adjoin F ({w} : Set R)) = _ at hn
  simpa [hm, hp.out.ne_zero.symm] using hn
private lemma x70 {w : K} (hζ : IsPrimitiveRoot w p) (E : IntermediateField K R)
    [FiniteDimensional K E] [Normal K E] (A : Subgroup (Kˣ ⧸ kthPowerSubgroup p K))
    (hE : ∀ b : Kˣ, (∃ y : E, y ^ p = algebraMap K E b) → mk b ∈ A) :
    ∀ {m : ℕ} (c : Fin m → Kˣ) (_ : ∀ e : Fin m → ZMod p, mk (∏ i, c i ^ (e i).val) ∈ A → e = 0)
      (r : Fin m → R) (_ : ∀ i, r i ^ p = algebraMap K R (c i)), let F := E ⊔ adjoin K (range r)
      FiniteDimensional K F ∧ Normal K F ∧ finrank K F = finrank K E * p ^ m ∧
      ∀ (d : Kˣ) (y : F), y ^ p = algebraMap K F d →
        ∃ e : Fin m → ZMod p, mk (d * ∏ i, c i ^ (e i).val) ∈ A
  | 0, _, _, r, _ => by
    have := Module.Free.of_divisionRing K E
    have h : E ⊔ adjoin K (range r) = E := by rw [Set.range_eq_empty, adjoin_empty, sup_bot_eq]
    let e := equivOfEq h; have := Module.Free.of_divisionRing K ↥(E ⊔ adjoin K (range r))
    exact ⟨e.symm.toLinearEquiv.finiteDimensional, h.symm ▸ inferInstance,
      by rw [e.toLinearEquiv.finrank_eq, pow_zero, mul_one], fun d y hy => ⟨0, by
        simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, Finset.prod_const_one, mul_one]
        exact hE d ⟨e y, ext (show (y : R) ^ p = _ from congrArg (·.1) hy)⟩⟩⟩
  | m + 1, c, hi, r, hr => by
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩; have _ : NeZero p := ⟨hp.out.ne_zero⟩
    have hsn (e : Fin m → ZMod p) (x : ZMod p) : ∏ i, c i ^ (snoc (α := fun _ => ZMod p)
        e x i).val = (∏ i, init c i ^ (e i).val) * c (.last m) ^ x.val := by
      rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, init]
    obtain ⟨hf0, hn0, hd0, hrad⟩ := x70 hζ E A hE (init c) (fun e he => funext fun i => by
        simpa only [Fin.snoc_castSucc, Pi.zero_apply] using congrFun
          (hi (snoc e 0) (by rwa [hsn, ZMod.val_zero, pow_zero, mul_one])) i.castSucc)
      (init r) fun i => hr i.castSucc
    let F0 := E ⊔ adjoin K (range (init r)); have _ := hf0; have _ := hn0
    have hnp (z : F0) (hz : z ^ p = algebraMap K F0 (c (.last m))) : False := by
      obtain ⟨e, he⟩ := hrad _ z hz; exact one_ne_zero (α := ZMod p) <| by
        simpa only [Fin.snoc_last, Pi.zero_apply] using congrFun
          (hi (snoc e 1) (by rwa [hsn, val_one, pow_one, mul_comm])) (.last m)
    have _ := (q21 hp.out hζ
      (fun z hz => hnp (algebraMap K F0 z) (by rw [← map_pow, hz])) (hr _)).2.1
    have hζF := hζ.map_of_injective (algebraMap K F0).injective
    obtain ⟨hdr, _⟩ := q21 hp.out hζF hnp (hr _)
    let F' := adjoin F0 ({r (.last m)} : Set R)
    have _ := finite_of_finrank_pos (hdr ▸ hp.out.pos); have _ : FiniteDimensional K F' :=
      Module.Finite.trans F0 F'
    have hFe : E ⊔ adjoin K (range r) = F0 ⊔ adjoin K {r (.last m)} := by
      conv_lhs => rw [← Fin.snoc_init_self r]
      rw [Fin.range_snoc, Set.insert_eq, Set.union_comm, adjoin_union, sup_assoc]
    let eF := q3a F' _ (by rw [restrictScalars_adjoin_eq_sup, ← hFe])
    have := Module.Free.of_divisionRing K F0; have := Module.Free.of_divisionRing F0 F'
    have := Module.Free.of_divisionRing K F'
    have := Module.Free.of_divisionRing K ↥(E ⊔ adjoin K (range r))
    refine ⟨eF.toLinearEquiv.finiteDimensional,
      hFe ▸ @IntermediateField.normal_sup K R _ _ _ F0 _ hn0 ‹_›, by
        rw [← eF.toLinearEquiv.finrank_eq, ← finrank_mul_finrank K F0 F', hd0, hdr, pow_succ,
          mul_assoc], fun d y hy => ?_⟩
    obtain ⟨t, ht, z, hz⟩ := w02 hζF (w03 d.ne_zero) hnp (hr _) (eF.symm y)
      (ext (show (y : R) ^ p = _ from congrArg (·.1) hy))
    obtain ⟨e, he⟩ := hrad (d * c _ ^ t) z
      (by rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]; exact hz)
    exact ⟨snoc e t, by rwa [hsn, val_natCast_of_lt ht, mul_comm _ (c _ ^ t), ← mul_assoc]⟩
private lemma w1f {m : ℕ} [CharZero K] {w : K} (hζ : IsPrimitiveRoot w p)
    (E : IntermediateField K R) [FiniteDimensional K E] [Normal K E]
    (A : Subgroup (Kˣ ⧸ kthPowerSubgroup p K))
    (hE : ∀ b : Kˣ, (∃ y : E, y ^ p = algebraMap K E b) → mk b ∈ A) (c : Fin m → Kˣ)
    (hi : ∀ e : Fin m → ZMod p, mk (∏ i, c i ^ (e i).val) ∈ A → e = 0) (r : Fin m → R)
    (hr : ∀ i, r i ^ p = algebraMap K R (c i)) :
    let F := E ⊔ adjoin K (range r)
    FiniteDimensional K F ∧ Normal K F ∧
    ∃ I : (F ≃ₐ[K] F) ≃* (E ≃ₐ[K] E) × (Fin m → Multiplicative (ZMod p)),
      ∀ (g : F ≃ₐ[K] F) (x : E), ((I g).1 x : R) = g ⟨x.1, (le_sup_left : E ≤ F) x.2⟩ := by
  let F := E ⊔ adjoin K (range r)
  obtain ⟨hFf, hFn, hFd, _⟩ := x70 hζ E A hE c hi r hr
  have : FiniteDimensional K F := hFf; have _ : Normal K F := hFn
  have : IsGalois K E := .mk; have _ : IsGalois K F := .mk
  let _ : Algebra E F := (inclusion (le_sup_left : E ≤ F)).toAlgebra
  have : IsScalarTower K E F := .of_algebraMap_eq fun _ => rfl
  let rF (i : Fin m) : F := ⟨r i, (le_sup_right : _ ≤ F) (subset_adjoin K _ ⟨i, rfl⟩)⟩
  let l i := x73 hζ (x18 (c i).ne_zero (ext (hr i) : rF i ^ p = _)) (ext (hr i))
  let f := (restrictNormalHom (K₁ := F) E).prod (MonoidHom.pi fun i => (l i).1)
  have rc := x49 (A := E) (B := F) fun _ => rfl
  refine ⟨hFf, hFn, .ofBijective f <| (Nat.bijective_iff_injective_and_card f).mpr
    ⟨(injective_iff_map_eq_one f).mpr fun g h1 => AlgEquiv.ext fun z => x74 (sup_le
      (fun x hx => ⟨⟨x, (le_sup_left : E ≤ F) hx⟩, ext <| (rc g ⟨x, hx⟩).symm.trans
        (by rw [show g.restrictNormal E = 1 from (Prod.mk.inj h1).1]; rfl), rfl⟩)
      (adjoin_le_iff.mpr <| Set.range_subset_iff.mpr fun i => ⟨rF i, show g (rF i) = _ by
        rw [(l i).2, show (l i).1 g = 1 from congrFun (Prod.mk.inj h1).2 i, toAdd_one, val_zero,
          pow_zero, map_one, one_mul], rfl⟩)) z.2,
     by rw [card_aut_eq_finrank K F, hFd, Nat.card_prod, card_aut_eq_finrank, Nat.card_pi]
        simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]⟩, rc⟩
private lemma w0d (hodd : Odd p) {r : F} (hζ : IsPrimitiveRoot r p) (w : ℕ → R)
    (hw0 : ∃ a : F, (∀ y : F, y ^ p ≠ a) ∧ w 0 = algebraMap F R a)
    (hst : ∀ k, w (k + 1) ^ p = w k) : ∀ n, finrank F (adjoin F ({w n} : Set R)) = p ^ n ∧
      ∀ y : adjoin F ({w n} : Set R), y ^ p ≠ ⟨w n, mem_adjoin_simple_self F (w n)⟩
  | 0 => by
    obtain ⟨a, ha, h0⟩ := hw0
    have hb : adjoin F {w 0} = ⊥ :=
      eq_bot_iff.mpr (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (h0 ▸ ⟨a, rfl⟩)))
    refine ⟨by rw [hb, IntermediateField.finrank_bot, pow_zero], fun y hy => ?_⟩
    obtain ⟨c, hc⟩ := mem_bot.mp (hb.le y.2)
    exact ha c <| (algebraMap F R).injective (by rw [map_pow, hc, ← h0]; exact congrArg (·.1) hy)
  | n + 1 => by
    obtain ⟨hdn, hnp⟩ := w0d hodd hζ w hw0 hst n; let Fn := adjoin F ({w n} : Set R)
    have _ := finite_of_finrank_pos (hdn ▸ pow_pos hp.out.pos n)
    obtain ⟨hd1, _⟩ := q21 hp.out
      (hζ.map_of_injective (algebraMap F Fn).injective) hnp (hst n)
    let E' := adjoin Fn ({w (n + 1)} : Set R)
    let e := q3a E' _ (x22 (F := F) (hst n))
    have _ := finite_of_finrank_pos (hd1 ▸ hp.out.pos)
    have : FiniteDimensional F E' := Module.Finite.trans Fn E'
    have := Module.Free.of_divisionRing F Fn; have := Module.Free.of_divisionRing Fn E'
    have := Module.Free.of_divisionRing F E'
    have := Module.Free.of_divisionRing F ↥(adjoin F ({w (n + 1)} : Set R))
    exact ⟨by rw [← e.toLinearEquiv.finrank_eq, ← finrank_mul_finrank F Fn E', hdn, hd1, pow_succ],
        fun y hy => hnp (Algebra.norm Fn (e.symm y)) <| by
        rw [← map_pow, (ext (show (y : R) ^ p = _ from congrArg (·.1) hy) :
          e.symm y ^ p = ⟨_, mem_adjoin_simple_self Fn _⟩), s3_norm hodd hnp (hst n)]⟩
private lemma x0f [IsAlgClosed R] (a : R) :
    ∃ f : ℕ → R, f 0 = a ∧ (∀ n, f (n + 1) ^ p = f n) ∧ ∀ n, f n ^ p ^ n = a := by
  let f : ℕ → R := Nat.rec a fun _ z => (exists_pow_nat_eq z hp.out.pos).choose
  have hs n : f (n + 1) ^ p = f n := (exists_pow_nat_eq (f n) hp.out.pos).choose_spec
  exact ⟨f, rfl, hs, fun n => by
    induction n with | zero => exact pow_one a | succ n ih => rw [pow_succ', pow_mul, hs, ih]⟩
private lemma x42 (z y : ℕ → F) (hz : ∀ n, IsPrimitiveRoot (z n) (p ^ n))
    (hzs : ∀ n, z (n + 1) ^ p = z n) (hy : ∀ n, y n ^ p ^ n = 1) (hys : ∀ n, y (n + 1) ^ p = y n) :
    ∃ a : ℤ_[p], ∀ n, y n = z n ^ (toZModPow n a).val := by
  have _ m : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have ch n := (hz n).eq_pow_of_pow_eq_one (hy n); let fn n := (ch n).choose; let f n : ℤ := fn n
  have hfs n := (ch n).choose_spec.2
  have hd (n : ℕ) : (p : ℤ) ^ n ∣ f (n + 1) - f n := by
    rw [← Nat.cast_pow, ← intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    simpa [f] using q27 (hz n) (a := fn (n + 1)) (b := fn n) (by
      rw [pr_15 (hz n).pow_eq_one, pr_15 (hz n).pow_eq_one, hfs, ← hys, ← hfs, ← pow_mul,
        mul_comm, pow_mul, hzs])
  exact ⟨ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub f p hd), fun n => by
    rw [toZModPow_ofIntSeq_of_pow_dvd_sub f p hd n, Int.cast_natCast, pr_15 (hz n).pow_eq_one,
      hfs]⟩
private lemma x65 {r : ℕ} (hr0 : r ≠ 0) (hr : r < p) {a z : F} (hz : z ≠ 0)
    (h : a ^ p = z ^ r) : ∃ b : F, b ^ p = z := ⟨a ^ r.gcdA p * z ^ r.gcdB p, by
  rw [mul_pow, ← zpow_natCast (a ^ _), ← zpow_natCast (z ^ _), ← zpow_mul, ← zpow_mul,
    mul_comm (r.gcdA p), zpow_mul, zpow_natCast, h, ← zpow_natCast z, ← zpow_mul, ← zpow_add₀ hz,
    mul_comm (r.gcdB p), ← Nat.gcd_eq_gcd_ab, (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) hr)).symm.gcd_eq_one, Nat.cast_one,
    zpow_one]⟩
private lemma x64 (hodd : Odd p) {z0 z1 w : K} (hz1 : IsPrimitiveRoot z1 p)
    (hnp0 : ∀ y : K, y ^ p ≠ z0) (hw0 : w ≠ 0) (hnpw : ∀ r c, c ^ p ≠ w * z0 ^ r) (zs : ℕ → R)
    (h0 : zs 0 = algebraMap K R z0) (hzs : ∀ n, zs (n + 1) ^ p = zs n) :
    ∀ n (y : adjoin K ({zs n} : Set R)), y ^ p ≠ algebraMap K _ w := by
  have hch := w0d hodd hz1 zs ⟨z0, hnp0, h0⟩ hzs
  let L (k : ℕ) := adjoin K ({zs k} : Set R)
  have hzL k := hz1.map_of_injective (algebraMap K (L k)).injective
  have h1 (m : ℕ) : ∀ z : L (m + 1), z ^ p ≠ algebraMap K _ w := by
    induction m with
    | zero => exact fun z hz =>
        let ⟨r, _, c, hc⟩ := w02 hz1 hw0 hnp0 (h0 ▸ hzs 0) z hz; hnpw r c hc
    | succ m ih =>
      intro z hz
      obtain ⟨r, hr, c, hc⟩ := w02 (hzL (m + 1)) (w03 hw0) (hch (m + 1)).2
        (hzs (m + 1)) ⟨z.1, show z.1 ∈ (adjoin _ _).restrictScalars K from
          (x22 (F := K) (hzs (m + 1))).ge z.2⟩
        (ext (show (z : R) ^ p = algebraMap K R w from congrArg (·.1) hz))
      rcases eq_or_ne r 0 with rfl | hr0
      · exact ih c (by rwa [pow_zero, mul_one] at hc)
      obtain ⟨hd0, _⟩ := q21 hp.out (hzL m) (hch m).2 (hzs m)
      let E0 := adjoin (L m) ({zs (m + 1)} : Set R)
      have := Module.Free.of_divisionRing (L m) E0
      have : FiniteDimensional (L m) E0 := finite_of_finrank_pos (hd0 ▸ hp.out.pos)
      let c0 : E0 := ⟨c.1, show c.1 ∈ E0.restrictScalars K from
        (x22 (F := K) (hzs m)).ge c.2⟩
      let wm := algebraMap K (L m) w; let zm : L m := ⟨zs m, mem_adjoin_simple_self K _⟩
      have hn0 := congrArg (Algebra.norm (L m)) (show c0 ^ p = algebraMap (L m) E0 wm *
        (⟨zs (m + 1), mem_adjoin_simple_self (L m) _⟩ : E0) ^ r from ext
          (show (c : R) ^ p = algebraMap K R w * zs (m + 1) ^ r from congrArg (·.1) hc))
      rw [map_pow, map_mul, map_pow, Algebra.norm_algebraMap, hd0,
        s3_norm hodd (hch m).2 (hzs m)] at hn0
      obtain ⟨b, hb⟩ := x65 hr0 hr
        (fun h => (hch m).2 0 (by rw [zero_pow hp.out.ne_zero]; exact h.symm))
        (show (Algebra.norm (L m) c0 * wm⁻¹) ^ p = zm ^ r by
          rw [mul_pow, hn0, inv_pow, mul_right_comm,
            mul_inv_cancel₀ (pow_ne_zero p (w03 hw0)), one_mul])
      exact (hch m).2 b hb
  rintro (_ | m) y hy
  · obtain ⟨c, hc⟩ := mem_bot.mp
      ((adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (h0 ▸ ⟨z0, rfl⟩)) : L 0 ≤ ⊥) y.2)
    exact hnpw 0 c <| (algebraMap K R).injective <| by
      rw [pow_zero, mul_one, map_pow, hc]; exact congrArg (·.1) hy
  · exact h1 m y hy
private lemma x93 {E : IntermediateField K R} [Algebra.IsAlgebraic K E]
    {Ks : ℕ → IntermediateField K R} (hm : Monotone Ks) (hdir : ∀ x : E, ∃ n, (x : R) ∈ Ks n)
    (t : ℕ → E ≃ₐ[K] E) (hts : ∀ k (x : E), (x : R) ∈ Ks k → t (k + 1) x = t k x) :
    ∃ g : E ≃ₐ[K] E, ∀ n (x : E), (x : R) ∈ Ks n → g x = t n x := by
  have hc {a b} (h : a ≤ b) (x : E) : (x : R) ∈ Ks a → t b x = t a x :=
    Nat.le_induction (fun _ => rfl) (fun k hk ih hx => (hts k x (hm hk hx)).trans (ih hx)) b h
  let ix x := (hdir x).choose; have hix x := (hdir x).choose_spec
  have hf (x : E) n (hx : (x : R) ∈ Ks n) : t (ix x) x = t n x :=
    (hc (le_max_left _ n) x (hix x)).symm.trans (hc (le_max_right _ n) x hx)
  have hl u v := hm (le_max_left (ix u) (ix v)) (hix u)
  have hr u v := hm (le_max_right (ix u) (ix v)) (hix v)
  let f : E →ₐ[K] E :=
    { toFun := fun x => t (ix x) x, map_one' := (hf 1 0 (one_mem _)).trans (map_one _)
      map_zero' := (hf 0 0 (zero_mem _)).trans (map_zero _)
      commutes' := fun c => (hf _ 0 ((Ks 0).algebraMap_mem c)).trans ((t 0).commutes c)
      map_mul' := fun u v => by
        rw [hf _ _ (mul_mem (hl u v) (hr u v)), map_mul, hf u _ (hl u v), hf v _ (hr u v)]
      map_add' := fun u v => by
        rw [hf _ _ (add_mem (hl u v) (hr u v)), map_add, hf u _ (hl u v), hf v _ (hr u v)] }
  exact ⟨ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun n x => hf x n⟩

end Helpers
private lemma x0a {G : Type*} [CommGroup G] {p r : ℕ}
    (hexp : ∀ g : G, g ^ p = 1) (hp : 0 < p) (y : Fin r → G) :
    Nat.card (Subgroup.closure (Set.range y)) ≤ p ^ r := by
  have : NeZero p := ⟨hp.ne'⟩
  let f : Multiplicative (Fin r → ZMod p) →* G :=
    ⟨⟨fun e => ∏ i, y i ^ (toAdd e i).val, by simp⟩, fun a b => by
      simp only [toAdd_mul, Pi.add_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, ← pr_15 (hexp _) (_ + _)]; simp⟩
  have hs : (closure (range y) : Set G) ⊆ range f :=
    (closure_le f.range).mpr <| Set.range_subset_iff.mpr fun i => by
      classical
      exact ⟨ofAdd (Pi.single i 1), show ∏ j, y j ^ (Pi.single (M := fun _ => ZMod p) i 1 j).val =
        y i by rw [Finset.prod_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h]; simp only
          [val_zero, pow_zero])
                 (by simp), Pi.single_eq_same, ← Nat.cast_one, pr_15 (hexp _), pow_one]⟩
  exact (Nat.card_mono (Set.finite_range f) hs).trans ((Finite.card_range_le f).trans (by simp))
private lemma x84 {p : ℕ} [hp : Fact p.Prime] {V : Type*} [CommGroup V]
    [Finite V] (hexp : ∀ v : V, v ^ p = 1) (A : Subgroup V) :
    ∀ m : ℕ, p ^ m ≤ Nat.card (V ⧸ A) →
      ∃ v : Fin m → V, ∀ e : Fin m → ZMod p, (∏ i : Fin m, (v i) ^ (e i).val) ∈ A → e = 0
  | 0, _ => ⟨Fin.elim0, fun _ _ => funext fun i => i.elim0⟩
  | m + 1, hle => by
    obtain ⟨v, hv⟩ := x84 hexp A m
      ((Nat.pow_le_pow_right hp.out.pos m.le_succ).trans hle)
    let q := mk' A; have _ : Fact (1 < p) := ⟨hp.out.one_lt⟩
    have hqe (x : V ⧸ A) : x ^ p = 1 :=
      let ⟨_, h⟩ := mk_surjective x; h ▸ by rw [← mk_pow, hexp]; rfl
    let B := closure (range (q ∘ v))
    have hlt : card B < card (V ⧸ A) :=
      (x0a hqe hp.out.pos (q ∘ v)).trans_lt
        ((Nat.pow_lt_pow_right hp.out.one_lt m.lt_succ_self).trans_le hle)
    obtain ⟨x, hx⟩ : ∃ x, x ∉ B := Classical.byContradiction fun h => hlt.ne <| by
      rw [show B = ⊤ from top_unique fun x _ => Classical.not_not.mp (h ⟨x, ·⟩), Subgroup.card_top]
    obtain ⟨w, rfl⟩ := mk_surjective x; refine ⟨snoc v w, fun e he => ?_⟩
    have hpr : q (∏ i, v i ^ (e i.castSucc).val) * q w ^ (e (.last m)).val = 1 := by
      simpa [Fin.prod_univ_castSucc, Fin.snoc_castSucc] using
        (show q (∏ i, snoc (α := fun _ => V) v w i ^ (e i).val) = 1 from (eq_one_iff _).mpr he)
    have hl : e (.last m) = 0 := Classical.byContradiction fun hne => hx <| by
      have hm := B.pow_mem (show q w ^ (e (.last m)).val ∈ B by
        rw [eq_inv_of_mul_eq_one_right hpr, map_prod]
        exact B.inv_mem (B.prod_mem fun i _ => B.pow_mem (subset_closure ⟨i, rfl⟩) _))
        (e (.last m))⁻¹.val
      rwa [← pow_mul, ← pr_15 (hqe _), Nat.cast_mul, natCast_zmod_val, natCast_zmod_val,
        mul_inv_cancel₀ hne, val_one, pow_one] at hm
    rw [hl, val_zero, pow_zero, mul_one] at hpr
    exact funext (Fin.lastCases hl (congrFun (hv _ ((eq_one_iff _).mp hpr))))
private lemma x11 {p m k : ℕ} [hp : Fact p.Prime] {K R : Type*} [Field K] [Field R]
    [Algebra K R] [IsAlgClosed R] (A : Subgroup (Kˣ ⧸ kthPowerSubgroup p K))
    (hc : card (Kˣ ⧸ kthPowerSubgroup p K) = p ^ (m + k)) (hA : card A ≤ p ^ k) :
    ∃ (c : Fin m → Kˣ) (r : Fin m → R),
      (∀ e : Fin m → ZMod p, mk (∏ i, c i ^ (e i).val) ∈ A → e = 0) ∧
      ∀ i, r i ^ p = algebraMap K R (c i) := by
  let Q := Kˣ ⧸ kthPowerSubgroup p K; let q : Kˣ →* Q := mk' (kthPowerSubgroup p K)
  have _ : Finite Q := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ hp.out.ne_zero)
  have h1 : p ^ k * p ^ m = card A * A.index :=
    (mul_comm _ _).trans ((pow_add p m k).symm.trans (hc.symm.trans A.card_mul_index.symm))
  have h2 : card A * A.index ≤ p ^ k * A.index := Nat.mul_le_mul_right A.index hA
  obtain ⟨v, hv⟩ := x84 (V := Q) x83 A m (A.index_eq_card ▸
    Nat.le_of_mul_le_mul_left (h1.le.trans h2) (pow_pos hp.out.pos k))
  obtain ⟨c, hc'⟩ : ∃ c : Fin m → Kˣ, ∀ i, q (c i) = v i :=
    ⟨fun i => (mk_surjective (v i)).choose, fun i => (mk_surjective (v i)).choose_spec⟩
  have hr i := exists_pow_nat_eq (algebraMap K R (c i : K)) hp.out.pos
  refine ⟨c, fun i => (hr i).choose, fun e he => hv e ?_, fun i => (hr i).choose_spec⟩
  rwa [show ∏ i, v i ^ (e i).val = q (∏ i, c i ^ (e i).val) by
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hc']]

/-- The multiplicative group `1 + q ℤ_[p]` as a subtype of `ℤ_[p]`. -/
def OnePlusQ (p q : ℕ) [Fact p.Prime] : Type :=
  {u : ℤ_[p] // (q : ℤ_[p]) ∣ (u - 1)}

lemma onePlusQ_inv_exists {p q : ℕ} [Fact p.Prime] (hdvd : p ∣ q)
    (u : OnePlusQ p q) : ∃ v : ℤ_[p], u.1 * v = 1 ∧ (q : ℤ_[p]) ∣ (v - 1) :=
  u.2.elim fun z hz => have hlt : ‖1 - u.1‖ < 1 := (norm_sub_rev (1 : ℤ_[p]) u.1).trans_lt <|
    (PadicInt.norm_lt_one_iff_dvd _).mpr ((Nat.cast_dvd_cast hdvd).trans ⟨z, hz⟩)
  have hu : IsUnit u.1 := PadicInt.isUnit_iff.mpr <| (PadicInt.norm_le_one u.1).antisymm (not_lt.mp
    fun h => (((norm_one.symm.trans (congrArg (‖·‖) (sub_add_cancel 1 u.1).symm)).trans_le
      (PadicInt.nonarchimedean _ u.1)).trans_lt (max_lt hlt h)).false); let w : ℤ_[p] := ↑hu.unit⁻¹
  ⟨w, hu.mul_val_inv, -(z * w), ((congrArg₂ (· - ·) (one_mul w).symm hu.mul_val_inv.symm).trans
    ((sub_mul 1 u.1 w).symm.trans (congrArg (· * w) ((neg_sub u.1 1).symm.trans (congrArg (-·) hz))
      ))).trans ((neg_mul _ w).trans ((congrArg (-·) (mul_assoc _ z w)).trans (mul_neg ..).symm))⟩

noncomputable instance instCommGroupOnePlusQ (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    CommGroup (OnePlusQ p q) where
  one := ⟨1, (sub_self (1 : ℤ_[p])).symm ▸ dvd_zero _⟩
  mul a b := ⟨a.1 * b.1, let ⟨x, hx⟩ := a.2; let ⟨y, hy⟩ := b.2; ⟨x * b.1 + y, ((sub_add_sub_cancel
    (a.1 * b.1) b.1 1).symm.trans (congrArg₂ (· + ·) ((sub_one_mul a.1 b.1).symm.trans (hx ▸
      mul_assoc _ x b.1)) hy)).trans (mul_add (q : ℤ_[p]) (x * b.1) y).symm⟩⟩
  inv a := ⟨_, (Classical.choose_spec (onePlusQ_inv_exists Fact.out a)).2⟩
  mul_assoc _ _ _ := ext (mul_assoc ..); one_mul _ := ext (one_mul _); mul_one _ := ext (mul_one _)
  mul_comm _ _ := ext (mul_comm ..); inv_mul_cancel a := ext <|
    (mul_comm _ a.1).trans (Classical.choose_spec (onePlusQ_inv_exists Fact.out a)).1
noncomputable instance instMetricSpaceOnePlusQ (p q : ℕ) [Fact p.Prime] :
    MetricSpace (OnePlusQ p q) := Subtype.metricSpace

/-- The compact pro-`p` semidirect product `ℤ_[p] ⋊ (1 + q ℤ_[p])`. -/
def ZpSemidirect (p q : ℕ) [Fact p.Prime] : Type :=
  ℤ_[p] × OnePlusQ p q

noncomputable instance instGroupZpSemidirect (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    Group (ZpSemidirect p q) where
  one := (0, 1)
  mul x y := (x.1 + x.2.1 * y.1, x.2 * y.2)
  inv x := (-(x.2⁻¹).1 * x.1, x.2⁻¹)
  mul_assoc x y z := Prod.ext ((add_assoc x.1 _ _).trans (congrArg (x.1 + ·)
    ((congrArg (_ + ·) (mul_assoc x.2.1 y.2.1 z.1)).trans (mul_add x.2.1 y.1 _).symm)))
    (mul_assoc x.2 y.2 z.2)
  one_mul x := Prod.ext ((zero_add _).trans (one_mul x.1)) (one_mul x.2); mul_one x := Prod.ext
    ((congrArg (x.1 + ·) (mul_zero x.2.1)).trans (add_zero x.1)) (mul_one x.2); inv_mul_cancel x :=
    Prod.ext ((congrArg (· + _) (neg_mul _ x.1)).trans (neg_add_cancel _)) (inv_mul_cancel x.2)

noncomputable instance instMetricSpaceZpSemidirect (p q : ℕ) [Fact p.Prime] :
    MetricSpace (ZpSemidirect p q) := Prod.metricSpaceMax

instance instT2ZpSemidirect (p q : ℕ) [Fact p.Prime] : T2Space (ZpSemidirect p q) := inferInstance

instance instCompactZpSemidirect (p q : ℕ) [Fact p.Prime] : CompactSpace (ZpSemidirect p q) := by
  have : CompactSpace ℤ_[p] := isCompact_univ_iff.mp <|
    isCompact_iff_totallyBounded_isComplete.mpr ⟨Metric.totallyBounded_iff.mpr fun d hdp =>
      let ⟨n, hn⟩ := exists_pow_neg_lt p hdp
      have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
      ⟨range fun k : Fin (p ^ n) => (k.1 : ℤ_[p]), Set.finite_range _, fun x _ =>
        Set.mem_biUnion ⟨⟨(toZModPow n x).val, val_lt _⟩, rfl⟩ <|
          x19 hn le_rfl ((q2c p n x _).mpr (by simp only [natCast_val, ringHom_map_cast]))⟩,
      completeSpace_iff_isComplete_univ.mp inferInstance⟩
  have he : {u : ℤ_[p] | (q : ℤ_[p]) ∣ (u - 1)} = range fun z : ℤ_[p] => 1 + q * z :=
    Set.ext fun _ => ⟨fun ⟨z, e⟩ => ⟨z, by linear_combination -e⟩,
      fun ⟨z, e⟩ => ⟨z, by linear_combination -e⟩⟩
  have : CompactSpace (OnePlusQ p q) := isCompact_iff_compactSpace.mp
    (show IsCompact {u : ℤ_[p] | _} from he.symm ▸ isCompact_range (by fun_prop))
  exact instCompactSpaceProd

instance instIsTopGroupZpSemidirect (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    IsTopologicalGroup (ZpSemidirect p q) := by
  have h1 (u : OnePlusQ p q) : u.1 * (u⁻¹).1 = 1 := congrArg (·.1) (mul_inv_cancel u)
  have hn u : ‖(u⁻¹ : OnePlusQ p q).1‖ = 1 :=
    isUnit_iff.mp ⟨⟨_, u.1, mul_comm u.1 _ ▸ h1 u, h1 u⟩, rfl⟩
  have hi : Continuous fun u : OnePlusQ p q => (u⁻¹).1 := Metric.continuous_iff.mpr fun u d hdp =>
    ⟨d, hdp, fun v hv => by
      rwa [dist_eq_norm, show (v⁻¹).1 - (u⁻¹).1 = -(v⁻¹).1 * (u⁻¹).1 * (v.1 - u.1) by
        linear_combination (u⁻¹).1 * h1 v - (v⁻¹).1 * h1 u, norm_mul, norm_mul, norm_neg, hn, hn,
        one_mul, one_mul]⟩
  exact { continuous_mul := (by fun_prop : Continuous fun x : ZpSemidirect p q × ZpSemidirect p q =>
            (x.1.1 + x.1.2.1 * x.2.1, (⟨x.1.2.1 * x.2.2.1, (x.1.2 * x.2.2).2⟩ : OnePlusQ p q)))
          continuous_inv := ((hi.comp continuous_snd).neg.mul continuous_fst).prodMk
            ((hi.comp continuous_snd).subtype_mk _) }
private lemma x82 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) [Fact (p ∣ p ^ s)] {Q : Type*} [Group Q] (hexp : ∀ g : Q, g ^ p = 1)
    (φ : ZpSemidirect p (p ^ s) →* Q)
    (hopen : IsOpen (φ.ker : Set (ZpSemidirect p (p ^ s)))) :
    Nat.card φ.range ≤ p ^ 2 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let inl : Multiplicative ℤ_[p] →* ZpSemidirect p (p ^ s) := ⟨⟨(toAdd ·, 1), rfl⟩,
    fun a b => Prod.ext (by change _ = toAdd a + 1 * toAdd b; simp only [toAdd_mul,
      one_mul]) (one_mul 1).symm⟩
  let inr : OnePlusQ p (p ^ s) →* ZpSemidirect p (p ^ s) :=
    ⟨⟨(0, ·), rfl⟩, fun u _ => Prod.ext (by change (0 : ℤ_[p]) = 0 + u.1 * 0; simp only [mul_zero,
      add_zero]) rfl⟩
  let f := φ.comp inr
  let mk1 (x : ℤ_[p]) : OnePlusQ p (p ^ s) := ⟨1 + p ^ s * x, x, by push_cast; ring⟩
  have hdv {m} (a b : OnePlusQ p (p ^ s)) :
      (p : ℤ_[p]) ^ m ∣ (a.1 - b.1) → (p : ℤ_[p]) ^ m ∣ ((a * b⁻¹).1 - 1) := fun ⟨c, hc⟩ =>
    ⟨(b⁻¹).1 * c, by
      have h1 : b.1 * (b⁻¹).1 = 1 := congrArg (·.1) (mul_inv_cancel b)
      change a.1 * (b⁻¹).1 - 1 = _; linear_combination (b⁻¹).1 * hc + h1⟩
  obtain ⟨ε, hdp, hb⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds (one_mem _))
  obtain ⟨M, hM⟩ := exists_pow_neg_lt p hdp
  have hbo {k} {u : OnePlusQ p (p ^ s)} (h : M ≤ k) (hu : (p : ℤ_[p]) ^ k ∣ (u.1 - 1)) : f u = 1 :=
    hb (max_lt (show dist (0 : ℤ_[p]) 0 < ε by
      simpa only [dist_self,
        gt_iff_lt] using hdp) (x19 hM h hu))
  have h1k (d : ℕ) : ∀ k, M - k = d → s < k → ∀ u, (p : ℤ_[p]) ^ k ∣ (u.1 - 1) → f u = 1 := by
    induction d with
    | zero => exact fun _ _ _ _ => hbo (by omega)
    | succ d ih =>
      intro k _ _ u ⟨z, hz⟩; let w := mk1 ((p : ℤ_[p]) ^ (k - 1 - s) * z)
      have hwp : (w ^ p).1 = (1 + (p : ℤ_[p]) ^ (k - 1) * z) ^ p :=
        (map_pow (⟨⟨(·.1), rfl⟩, fun _ _ => rfl⟩ : OnePlusQ p (p ^ s) →* ℤ_[p]) w p).trans
          (congrArg (· ^ p) (show w.1 = _ by
            change 1 + _ = _; rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]))
      have hd := x98 p hodd (by omega : 1 ≤ k - 1) 1 z
      rw [pow_one, ← hwp, show k - 1 + 1 = k by omega,
        show 1 + (p : ℤ_[p]) ^ k * z = u.1 by linear_combination -hz, dvd_sub_comm] at hd
      have h1 := ih (k + 1) (by omega) (by omega) _ (hdv u (w ^ p) hd)
      rwa [map_mul, map_inv, map_pow, hexp, inv_one, mul_one] at h1
  have hcg {a b} (h : (p : ℤ_[p]) ^ (s + 1) ∣ (a.1 - b.1)) : f a = f b := eq_of_mul_inv_eq_one
    (by rw [← map_inv, ← map_mul]; exact h1k _ _ rfl s.lt_succ_self _ (hdv a b h))
  have huk (k : ℕ) : f (mk1 k) = f (mk1 1) ^ k := by
    induction k with
    | zero => rw [pow_zero, show mk1 ↑(0 : ℕ) = 1 from ext (by change 1 + _ = 1; simp), map_one]
    | succ k ih =>
      rw [pow_succ, ← ih, ← map_mul]
      exact hcg ((show (mk1 ↑(k + 1)).1 - (mk1 k * mk1 1).1 = -k * (p : ℤ_[p]) ^ (2 * s) by
        change 1 + _ - (1 + _) * (1 + _) = _; rw [two_mul, pow_add]; push_cast; ring) ▸
        dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  have hmod (x : ℤ_[p]) : ∃ j : Fin p, ∃ b, x = j.1 + p * b :=
    let r := (toZModPow 1 x).val; let ⟨b, e⟩ := (q2c p 1 x r).mpr (by
        simp only [natCast_val, ringHom_map_cast, r])
    ⟨⟨r, pow_one p ▸ val_lt _⟩, b, by rw [pow_one (p : ℤ_[p])] at e; linear_combination e⟩
  let fn (jk : Fin p × Fin p) : Q := φ (inl (ofAdd 1)) ^ jk.1.1 * f (mk1 1) ^ jk.2.1
  refine (Nat.card_mono (Set.finite_range fn) ?_).trans
    ((Finite.card_range_le fn).trans (by simp [sq]))
  rintro _ ⟨⟨a, u⟩, rfl⟩; obtain ⟨z, hz⟩ := u.2; push_cast at hz
  obtain ⟨j, b, rfl⟩ := hmod a; obtain ⟨k, t, rfl⟩ := hmod z; refine ⟨(j, k), symm ?_⟩
  rw [show ((j.1 + p * b, u) : ZpSemidirect p (p ^ s)) =
      inl (ofAdd 1) ^ j.1 * inl (ofAdd b) ^ p * inr u by
    rw [← map_pow inl, ← map_pow inl]; exact Prod.ext
      (by change _ = j.1 • (1 : ℤ_[p]) + 1 * (p • b) + (1 * 1) * 0; simp)
      (by change u = 1 * 1 * u; rw [one_mul, one_mul]),
    map_mul, map_mul, map_pow, map_pow, hexp, mul_one]
  exact congrArg (_ * ·) ((hcg (b := mk1 k.1)
    ⟨t, by change u.1 - (1 + _) = _; rw [pow_succ]; linear_combination hz⟩).trans (huk k.1))
private lemma x41 {p : ℕ} (s : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {z w : K} (hζ : z ^ p ^ s = 1) (hv0 : w ≠ 0)
    (hw1 : q00 p K w = 1) (r : ℕ) (c : K) : c ^ p ≠ w * z ^ r := fun h => by
  have hz1 : (z ^ r) ^ p ^ s = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hz0 : z ^ r ≠ 0 := fun e =>
    zero_ne_one ((zero_pow (pow_ne_zero s hp.out.ne_zero)).symm.trans (e ▸ hz1))
  have hc0 : c ≠ 0 := fun e => mul_ne_zero hv0 hz0 (by
      simp only [← h, e, ne_eq, hp.out.ne_zero, not_false_eq_true, zero_pow])
  have hv := (nV_pw p K hc0 p).symm.trans (h.symm ▸ nV_m p K hv0 hz0)
  rw [hw1, (mul_eq_zero.mp ((nV_pw p K hz0 _).symm.trans (hz1.symm ▸ nV_1 p K))
    ).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero s hp.out.ne_zero)), add_zero] at hv
  exact (Nat.one_lt_cast.mpr hp.out.one_lt : (1 : ℤ) < p).not_ge
    (Int.le_of_dvd one_pos ⟨_, hv.symm⟩)
private noncomputable def x63 {p q s : ℕ} [hp : Fact p.Prime] [Fact (p ∣ q)]
    {K R : Type*} [Field K] [Field R] [Algebra K R] {E : IntermediateField K R}
    {Ks : ℕ → IntermediateField K R} (hK : ∀ n, Ks n ≤ E) [∀ n, FiniteDimensional K (Ks n)]
    (hm : Monotone Ks) (hdir : ∀ x : E, ∃ n, (x : R) ∈ Ks n) (e : (E ≃ₐ[K] E) ≃* ZpSemidirect p q)
    (hs : ∀ n g, (∀ x : E, (x : R) ∈ Ks n → g x = x) ↔
      (p : ℤ_[p]) ^ n ∣ (e g).1 ∧ (p : ℤ_[p]) ^ (s + n) ∣ ((e g).2.1 - 1)) :
    (E ≃ₐ[K] E) ≃ₜ* ZpSemidirect p q :=
  ⟨e, continuous_of_continuousAt_one e.toMonoidHom <| Metric.tendsto_nhds.mpr fun d hdp => by
    obtain ⟨n, hn⟩ := exists_pow_neg_lt p hdp
    refine Filter.mem_of_superset ((x21 (hK n)).mem_nhds (one_mem _)) fun g hg => ?_
    obtain ⟨ha, hu⟩ := (hs n g).mp fun x hx => hg ⟨x, ⟨x.1, hx⟩, rfl⟩; rw [map_one]
    exact max_lt (x19 hn le_rfl (show _ ∣ (e g).1 - 0 by simpa only [sub_zero] using ha))
      (x19 hn (Nat.le_add_left n s) hu),
   continuous_of_continuousAt_one e.symm.toMonoidHom <| continuousAt_def.mpr fun W hW => by
    classical
    obtain ⟨L, hLf, hLW⟩ := (krullTopology_mem_nhds_one_iff K E _).mp (by simpa using hW)
    have _ := hLf; let B := Module.finBasis K L
    let n := Finset.univ.sup fun i => (hdir (B i)).choose
    refine Metric.mem_nhds_iff.mpr ⟨(p : ℝ) ^ (-(↑(s + n) : ℤ)), zpow_pos
      (Nat.cast_pos.mpr hp.out.pos) _, fun z hz => hLW fun y => ((hs n _).mpr ?_) y.1 <| by
        rw [congrArg (·.1) (B.sum_repr y).symm, AddSubmonoidClass.coe_finsetSum,
          AddSubmonoidClass.coe_finsetSum]
        exact sum_mem fun i _ => smul_mem _
          (hm (Finset.le_sup (Finset.mem_univ i)) (hdir (B i)).choose_spec)⟩
    change _ ∣ (e (e.symm z)).1 ∧ _ ∣ (e (e.symm z)).2.1 - 1; rw [e.apply_symm_apply]
    have d1 : dist z.1 0 ≤ _ := (le_max_left _ (dist z.2 1)).trans hz.le
    have d2 : dist z.2.1 1 ≤ _ := (le_max_right (dist z.1 0) _).trans hz.le
    rw [dist_eq_norm, sub_zero] at d1; rw [dist_eq_norm] at d2
    exact ⟨dvd_trans (pow_dvd_pow _ (Nat.le_add_left n s))
        ((q13 p (s + n) z.1).mpr d1),
      (q13 p (s + n) _).mpr d2⟩⟩
private lemma x87 {p q s : ℕ} [hp : Fact p.Prime] (hq : q = p ^ s) [Fact (p ∣ q)]
    {K F : Type*} [Field K] [Field F] [Algebra K F] {r0 v : K} (z w : ℕ → F)
    (hz : ∀ n, IsPrimitiveRoot (z n) (p ^ (s + n))) (hzs : ∀ n, z (n + 1) ^ p = z n)
    (hz0 : z 0 = algebraMap K F r0) (hw0 : ∀ n, w n ≠ 0) (hws : ∀ n, w (n + 1) ^ p = w n)
    (hwp : ∀ n, w n ^ p ^ n = algebraMap K F v) : ∃ I : (F ≃ₐ[K] F) →* ZpSemidirect p q,
      (∀ m g (r : F), r ^ p ^ m = 1 → g r = r ^ (toZModPow m (I g).2.1).val) ∧
      ∀ g n, g (w n) = (z n ^ p ^ s) ^ (toZModPow n (I g).1).val * w n := by
  have _ m : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩; let u n := z n ^ p ^ s
  have hxP n : IsPrimitiveRoot (u n) (p ^ n) := (hz n).pow (pow_pos hp.out.pos _) (pow_add p s n)
  have hxs n : u (n + 1) ^ p = u n := by rw [← pow_mul, mul_comm, pow_mul, hzs]
  have hul (g : F ≃ₐ[K] F) := x42 u (g ∘ u) hxP hxs
    (fun n => by simp [← map_pow, (hxP n).pow_eq_one]) fun n => by simp [← map_pow, hxs]
  have hal (g : F ≃ₐ[K] F) := x42 u (fun n => g (w n) * (w n)⁻¹) hxP hxs
    (fun n => by rw [mul_pow, ← map_pow, hwp, g.commutes, ← hwp, inv_pow,
                   mul_inv_cancel₀ (pow_ne_zero _ (hw0 n))])
    fun n => by rw [mul_pow, ← map_pow, inv_pow, hws]
  let fa g := (hal g).choose; let fu g := (hul g).choose
  have hxu g n : g (u n) = u n ^ (toZModPow n (fu g)).val := (hul g).choose_spec n
  have hwa g n : g (w n) = u n ^ (toZModPow n (fa g)).val * w n := by
    rw [← (hal g).choose_spec n, inv_mul_cancel_right₀ (hw0 n)]
  have hcy m (g : F ≃ₐ[K] F) (r : F) (h : r ^ p ^ m = 1) : g r = r ^ (toZModPow m (fu g)).val := by
    obtain ⟨j, _, rfl⟩ := (hxP m).eq_pow_of_pow_eq_one h
    rw [map_pow, hxu, ← pow_mul, mul_comm, pow_mul]
  have huq g : (q : ℤ_[p]) ∣ (fu g - 1) := by
    rw [hq, Nat.cast_pow, q2c, map_one]
    exact q27 (hz 0) ((hcy _ g _ (hz 0).pow_eq_one).symm.trans
      (by rw [← Nat.cast_one, pr_15 (hz 0).pow_eq_one, pow_one, hz0, g.commutes]))
  have ez {a b} (h : ∀ n, u n ^ (toZModPow n a).val = u n ^ (toZModPow n b).val) : a = b :=
    ext_of_toZModPow.mp fun n => q27 (hxP n) (h n)
  exact ⟨⟨⟨fun g => (fa g, ⟨fu g, huq g⟩), Prod.ext
      (ez fun n => mul_right_cancel₀ (hw0 n) <| (hwa 1 n).symm.trans <| by
        change _ = u n ^ (toZModPow n 0).val * w n; simp)
      (ext <| ez fun n => (hxu 1 n).symm.trans <| by
        change _ = u n ^ (toZModPow n 1).val
        rw [one_apply, map_one, ← Nat.cast_one, pr_15 (hxP n).pow_eq_one, pow_one])⟩,
    fun g t => Prod.ext (ez fun n => mul_right_cancel₀ (hw0 n) <| (hwa _ n).symm.trans <| by
        change g (t (w n)) = u n ^ (toZModPow n (fa g + fu g * fa t)).val * w n
        rw [hwa t, map_mul, map_pow, hxu, hwa g, ← mul_assoc, ← pow_mul, ← pow_add, map_add,
          map_mul, ← pr_15 (hxP n).pow_eq_one (_ + _), add_comm]; simp)
      (ext <| ez fun n => (hxu _ n).symm.trans <| by
        change g (t (u n)) = u n ^ (toZModPow n (fu g * fu t)).val
        rw [hxu t, map_pow, hxu g, ← pow_mul, map_mul, ← pr_15 (hxP n).pow_eq_one (_ * _)]
        simp)⟩, hcy, hwa⟩
private lemma x4d (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ∃ (s : ℕ) (_ : 1 ≤ s) (_ : pPowerRootsCard p K = p ^ s) (_ : Fact (p ∣ pPowerRootsCard p K))
      (Kstage : ℕ → IntermediateField K (AlgebraicClosure K)),
      (∀ n, Kstage n ≤ kummerExt p K ϖ ∧ FiniteDimensional K (Kstage n) ∧ Normal K (Kstage n) ∧
        Module.finrank K (Kstage n) = p ^ (2 * n)) ∧
      kummerExt p K ϖ ≤ maxProPExt p K ∧
      Normal K (kummerExt p K ϖ) ∧
      ∃ iso : (kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) ≃ₜ*
          ZpSemidirect p (pPowerRootsCard p K),
        (∀ (n : ℕ) (σ : kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ),
          (∀ x : kummerExt p K ϖ, (x : AlgebraicClosure K) ∈ Kstage n → σ x = x) ↔
            (p : ℤ_[p]) ^ n ∣ (iso σ).1 ∧ (p : ℤ_[p]) ^ (s + n) ∣ ((iso σ).2.1 - 1)) ∧
        (∀ (m : ℕ) (σ : kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) (ζ : kummerExt p K ϖ),
          ζ ^ (p ^ m) = 1 →
            ∃ u : ℕ, (p : ℤ_[p]) ^ m ∣ ((iso σ).2.1 - (u : ℤ_[p])) ∧ σ ζ = ζ ^ u) := by
  let R := AlgebraicClosure K; have _ m : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨s, r0, hs, hq_eq, h0z, hnp0, _⟩ := x50 p K hq
  have s0 := (one_pos.trans_le hs).ne'; have ht := Nat.sub_add_cancel hs
  have hpd : Fact (p ∣ pPowerRootsCard p K) := ⟨hq_eq ▸ dvd_pow_self p s0⟩
  let q := pPowerRootsCard p K; have _ : Fact (1 < p ^ s) := ⟨one_lt_pow₀ hp.out.one_lt s0⟩
  obtain ⟨hv0, hw1⟩ := (q14 p K ϖ).mp hϖ
  obtain ⟨zs, h0r, hrs, hrp0⟩ := x0f (p := p) (algebraMap K R r0)
  obtain ⟨ws, hw0s, hvs, hvp⟩ := x0f (p := p) (algebraMap K R ϖ)
  have hr1 := w0b hp.out hs h0z
  have hrp n : IsPrimitiveRoot (zs n) (p ^ (s + n)) := by
    rw [← ht, add_right_comm]; refine x26 hp.out
      (by rw [← add_right_comm, ht, add_comm, pow_add, pow_mul, hrp0, ← map_pow, h0z.pow_eq_one,
            map_one]) fun h1 => hr1.ne_one hp.out.one_lt <| (algebraMap K R).injective ?_
    rw [map_one, map_pow, ← hrp0 n, ← pow_mul, ← pow_add, add_comm, h1]
  have hw_ne n : ws n ≠ 0 := fun h => w03 hv0 (by rw [← hvp n, h, zero_pow (NeZero.ne _)])
  let Ks (n : ℕ) : IntermediateField K R := adjoin K {zs n, ws n}
  have hzK n : zs n ∈ Ks n := subset_adjoin K _ (.inl rfl); have hwK n : ws n ∈ Ks n :=
    subset_adjoin K _ (.inr rfl)
  have hz1 n (α : R) (h : α ^ p ^ (s + n) = 1) : α ∈ Ks n :=
    let ⟨j, _, e⟩ := (hrp n).eq_pow_of_pow_eq_one h; e ▸ pow_mem (hzK n) j
  have hmem n (α : R) (h : α ^ p ^ (s + n) = 1 ∨ α ^ p ^ n = algebraMap K R ϖ) : α ∈ Ks n :=
    h.elim (hz1 n α) fun h2 => inv_mul_cancel_right₀ (hw_ne n) α ▸ mul_mem (hz1 n _ <| by
      rw [mul_pow, inv_pow, pow_add, mul_comm (p ^ s), pow_mul, pow_mul, h2, hvp n, ← inv_pow,
        ← mul_pow, mul_inv_cancel₀ (w03 hv0), one_pow]) (hwK n)
  have hst n : Ks n ≤ kummerExt p K ϖ ∧ FiniteDimensional K (Ks n) ∧
      Normal K (Ks n) ∧ finrank K (Ks n) = p ^ (2 * n) := by
    let Kc := adjoin K ({zs n} : Set R); let E' := adjoin Kc ({ws n} : Set R)
    have hcd := (w0d hodd hr1 zs ⟨r0, hnp0, h0r⟩ hrs n).1
    have _ := finite_of_finrank_pos (hcd ▸ pow_pos hp.out.pos n)
    have hrd := (w0d hodd (hr1.map_of_injective (algebraMap K Kc).injective) ws
      ⟨_, x64 hodd hr1 hnp0 hv0 (x41 s h0z.pow_eq_one hv0 hw1) zs h0r hrs n,
        hw0s⟩ hvs n).1
    have _ := finite_of_finrank_pos (hrd ▸ pow_pos hp.out.pos n); have _ : FiniteDimensional K E' :=
      Module.Finite.trans Kc E'
    let e := q3a E' (Ks n)
      (by rw [restrictScalars_adjoin_eq_sup, ← adjoin_union, Set.singleton_union])
    have := Module.Free.of_divisionRing K Kc; have := Module.Free.of_divisionRing Kc E'
    have := Module.Free.of_divisionRing K E'; have := Module.Free.of_divisionRing K (Ks n)
    refine ⟨w17 (subset_adjoin K _ ⟨s + n, .inl (hrp n).pow_eq_one⟩)
        (subset_adjoin K _ ⟨n, .inr (hvp n)⟩), e.toLinearEquiv.finiteDimensional,
      normal_iff_forall_map_le.mpr fun f => ?_, by
        rw [← e.toLinearEquiv.finrank_eq, ← finrank_mul_finrank K Kc E', hcd, hrd, ← pow_add,
          two_mul]⟩
    rw [adjoin_map, Set.image_pair]
    exact w17 (hz1 n _ (by rw [← map_pow, (hrp n).pow_eq_one, map_one]))
      (hmem n _ (.inr (by rw [← map_pow, hvp n, f.commutes])))
  have hke : kummerExt p K ϖ = ⨆ n, Ks n := le_antisymm
    (adjoin_le_iff.mpr fun α ⟨n, h⟩ => le_iSup Ks n <| hmem n α <|
      h.imp (fun h1 => by rw [pow_add, mul_comm, pow_mul, h1, one_pow]) id)
    (iSup_le fun n => (hst n).1)
  have hm : Monotone Ks := monotone_nat_of_le_succ fun n =>
    w17 (hrs n ▸ pow_mem (hzK _) p) (hvs n ▸ pow_mem (hwK _) p)
  have _ n : FiniteDimensional K (Ks n) := (hst n).2.1
  have _ n : Normal K (Ks n) := (hst n).2.2.1; have _ n : IsGalois K (Ks n) := .mk
  let E := kummerExt p K ϖ
  have hkle : kummerExt p K ϖ ≤ maxProPExt p K := by
    rw [hke]; exact iSup_le fun n => le_sSup ⟨(hst n).2.1, (hst n).2.2.1,
      .of_card (by rw [card_aut_eq_finrank, (hst n).2.2.2])⟩
  have hkn : Normal K (kummerExt p K ϖ) := by rw [hke]; exact normal_iSup K R Ks
  have : IsGalois K E := .mk; have hdir (x : E) : ∃ n, (x : R) ∈ Ks n :=
    Set.mem_iUnion.mp ((coe_iSup_of_directed hm.directed_le).symm ▸ hke ▸ x.2)
  let zE (n : ℕ) : E := ⟨zs n, (hst n).1 (hzK n)⟩; let wE (n : ℕ) : E := ⟨ws n, (hst n).1 (hwK n)⟩
  have hw0 n : wE n ≠ 0 := fun h => hw_ne n (congrArg (·.1) h)
  have hzP n : IsPrimitiveRoot (zE n) (p ^ (s + n)) :=
    (IsPrimitiveRoot.map_iff_of_injective E.val.injective).mp (hrp n)
  obtain ⟨I, hcy, hwa⟩ := x87 hq_eq zE wE hzP (fun n => ext (hrs n)) (ext h0r) hw0
    (fun n => ext (hvs n)) fun n => (ext (hvp n) : wE n ^ p ^ n = algebraMap K E ϖ)
  have hzu σ n : σ (zE n) = zE n ^ (toZModPow (s + n) (I σ).2.1).val := hcy _ σ _ (hzP n).pow_eq_one
  have heq n {σ t : E ≃ₐ[K] E} : (∀ x : E, (x : R) ∈ Ks n → σ x = t x) ↔
      toZModPow n (I σ).1 = toZModPow n (I t).1 ∧
      toZModPow (s + n) (I σ).2.1 = toZModPow (s + n) (I t).2.1 :=
    ⟨fun h => ⟨q27 ((hzP n).pow (pow_pos hp.out.pos _) (pow_add p s n)) <|
        mul_right_cancel₀ (hw0 n) <| (hwa σ n).symm.trans ((h _ (hwK n)).trans (hwa t n)),
      q27 (hzP n) <| (hzu σ n).symm.trans ((h _ (hzK n)).trans (hzu t n))⟩,
     fun ⟨ha, hu⟩ x hx => (apply_symm_apply t (σ x)).symm.trans <| congrArg t <|
       x74 (σ := t⁻¹ * σ) (w17
         ⟨zE n, t.symm_apply_eq.mpr ((hzu σ n).trans (hu ▸ (hzu t n).symm)), rfl⟩
         ⟨wE n, t.symm_apply_eq.mpr ((hwa σ n).trans (ha ▸ (hwa t n).symm)), rfl⟩) hx⟩
  have hIs n σ : (∀ x : E, (x : R) ∈ Ks n → σ x = x) ↔
      (p : ℤ_[p]) ^ n ∣ (I σ).1 ∧ (p : ℤ_[p]) ^ (s + n) ∣ ((I σ).2.1 - 1) := by
    rw [← sub_zero (I σ).1, q2c, q2c]
    exact (heq n (t := 1)).trans (by rw [map_one]; rfl)
  have hsrj : Function.Surjective I := fun y => by
    let mp n (x : ZpSemidirect p q) : Fin (p ^ n) × Fin (p ^ n) :=
      (⟨(toZModPow n x.1).val, val_lt _⟩, ⟨(toZModPow (s + n) x.2.1).val / p ^ s,
        Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact val_lt _)⟩)
    have hmp n {a b} (h : mp n a = mp n b) :
        toZModPow n a.1 = toZModPow n b.1 ∧ toZModPow (s + n) a.2.1 = toZModPow (s + n) b.2.1 := by
      have hr (u : OnePlusQ p q) : (toZModPow (s + n) u.1).val % p ^ s = 1 := by
        have hc := congrArg ZMod.val (cast_toZModPow s (s + n) (Nat.le_add_right s n) u.1)
        rwa [((q2c p s u.1 1).mp (by rw [← Nat.cast_pow, ← hq_eq]; exact u.2)).trans
          (map_one _), val_one, cast_eq_val, val_natCast] at hc
      refine ⟨val_injective _ (congrArg (Fin.val ∘ Prod.fst) h), val_injective _ ?_⟩
      rw [← Nat.div_add_mod (toZModPow _ a.2.1).val (p ^ s), ← Nat.div_add_mod
        (toZModPow _ b.2.1).val (p ^ s), show (toZModPow _ a.2.1).val / p ^ s = _ from
          congrArg (Fin.val ∘ Prod.snd) h, hr a.2, hr b.2]; rfl
    have hts n : ∃ t : E ≃ₐ[K] E, toZModPow n (I t).1 = toZModPow n y.1 ∧
        toZModPow (s + n) (I t).2.1 = toZModPow (s + n) y.2.1 := by
      let _ : Algebra (Ks n) E := (inclusion (hst n).1).toAlgebra
      have : IsScalarTower K (Ks n) E := .of_algebraMap_eq fun _ => rfl
      obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card
        (fun g : Ks n ≃ₐ[K] Ks n => mp n (I (g.liftNormal E)))).mpr
        ⟨fun g1 g2 h => AlgEquiv.ext fun x => (inclusion (hst n).1).injective <|
          (g1.liftNormal_commutes E x).symm.trans
            (((heq n).mpr (hmp n h) ⟨x.1, (hst n).1 x.2⟩ x.2).trans (g2.liftNormal_commutes E x)),
         by rw [card_aut_eq_finrank, (hst n).2.2.2, two_mul, pow_add, Nat.card_prod,
              Nat.card_fin]⟩).2 (mp n y)
      exact ⟨g.liftNormal E, hmp n hg⟩
    have hsg n := (hts n).choose_spec
    have hct {a b} (h : a ≤ b) {u v w : ℤ_[p]} (hu : toZModPow b u = toZModPow b w)
        (hv : toZModPow a v = toZModPow a w) : toZModPow a u = toZModPow a v := by
      rw [← cast_toZModPow a b h, hu, cast_toZModPow a b h, hv]
    obtain ⟨σ, hf⟩ := x93 hm hdir (fun n => (hts n).choose) fun k => (heq k).mpr
      ⟨hct k.le_succ (hsg (k + 1)).1 (hsg k).1, hct (s + k).le_succ (hsg (k + 1)).2 (hsg k).2⟩
    have hσy n := ((heq n).mp (hf n)).imp (·.trans (hsg n).1) (·.trans (hsg n).2)
    exact ⟨σ, Prod.ext (ext_of_toZModPow.mp fun n => (hσy n).1) (ext <| ext_of_toZModPow.mp fun n =>
      hct (Nat.le_add_left n s) (hσy n).2 rfl)⟩
  let eqv : (E ≃ₐ[K] E) ≃* ZpSemidirect p q := .ofBijective I
    ⟨(injective_iff_map_eq_one I).mpr fun σ h1 => AlgEquiv.ext fun x => let ⟨n, hx⟩ := hdir x
      (hIs n σ).mpr (h1 ▸ ⟨dvd_zero _, by
        change _ ∣ (1 : ℤ_[p]) - 1; rw [sub_self]; exact dvd_zero _⟩) x hx, hsrj⟩
  exact ⟨s, hs, hq_eq, hpd, Ks, hst, hkle, hkn,
    x63 (fun n => (hst n).1) hm hdir eqv hIs, hIs, fun m σ ζ h =>
      ⟨(toZModPow m (I σ).2.1).val, (q2c p m (I σ).2.1 _).mpr
        (by rw [map_natCast, natCast_zmod_val]), hcy m σ ζ h⟩⟩

/-- Structure of `Gal(kummerExt p K ϖ / K)` as `ℤ_[p] ⋊ (1 + q ℤ_[p])` for odd `p` and `q > 1`. -/
theorem kummer_galois_structure (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ∃ _ : Fact (p ∣ pPowerRootsCard p K),
      kummerExt p K ϖ ≤ maxProPExt p K ∧ Normal K (kummerExt p K ϖ) ∧
      Nonempty ((kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) ≃ₜ*
        ZpSemidirect p (pPowerRootsCard p K)) :=
  let ⟨_, _, _, h, _, _, hle, hn, iso, _⟩ := x4d p hodd K hq hϖ
  ⟨h, hle, hn, ⟨iso⟩⟩
private lemma q25 (p : ℕ) (K : Type*) [Field K] : Normal K (maxProPExt p K) := by
  let S := {L : IntermediateField K (AlgebraicClosure K) |
    FiniteDimensional K L ∧ Normal K L ∧ IsPGroup p (L ≃ₐ[K] L)}
  have _ (L : S) : Normal K L.1 := L.2.2.1
  rw [show maxProPExt p K = ⨆ L : S, L.1 from sSup_eq_iSup' S]
  exact normal_iSup K (AlgebraicClosure K) Subtype.val
private lemma x9c {p q s n r : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hs : 1 ≤ s)
    (hq : q = p ^ s) [Fact (p ∣ q)] {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {M E Ks F : IntermediateField K Ω} [hf : FiniteDimensional K F] [hn : Normal K F]
    [Normal K M] [Normal K E] (hFM : F ≤ M) (hKs : Ks ≤ E) (hKF : Ks ≤ F) (hkle : E ≤ M)
    (iso : (E ≃ₐ[K] E) ≃ₜ* ZpSemidirect p q)
    (hiso : ∀ t, (∀ x : E, x.1 ∈ Ks → t x = x) ↔
      (p : ℤ_[p]) ^ n ∣ (iso t).1 ∧ (p : ℤ_[p]) ^ (s + n) ∣ ((iso t).2.1 - 1))
    {P : Type*} [Group P] [Finite P] (hPc : p ^ (r + 3) ≤ card P) (hPe : ∀ g : P, g ^ p = 1)
    (l : (inclusion hKF).fieldRange.fixingSubgroup →* P) (hψs : Function.Surjective l)
    (hZc : ∀ g, (∀ x : F, x.1 ∈ E → g.1 x = x) → l g ∈ center P)
    (y : Fin r → M ≃ₐ[K] M) (b : Bool) (hb : b → Ks = ⊥)
    (hy : _root_.closure ((bif b then Subgroup.normalClosure (range y)
      else closure (range y) : Subgroup _) : Set _) =
        {σ : M ≃ₐ[K] M | ∀ α : M, α.1 ∈ E → σ α = α}) : False := by
  subst hq; let L := E ⊓ F
  have : IsGalois K M := .mk; have _ : IsGalois K F := .mk
  have : Fact (p ∣ p ^ (s + n)) := ⟨dvd_pow_self p (by omega)⟩; let iE := inclusion hkle
  obtain ⟨rF, rcF⟩ : ∃ r : (M ≃ₐ[K] M) →* F ≃ₐ[K] F,
      ∀ (g : M ≃ₐ[K] M) (x : F), (r g x : Ω) = g ⟨x.1, hFM x.2⟩ := by
    let _ : Algebra F M := (inclusion hFM).toAlgebra
    have : IsScalarTower K F M := .of_algebraMap_eq fun _ => rfl
    exact ⟨restrictNormalHom F, x49 (A := F) (B := M) fun _ => rfl⟩
  obtain ⟨rLE, rcLE, hrLEs⟩ : ∃ r : (E ≃ₐ[K] E) →* L ≃ₐ[K] L,
      (∀ (g : E ≃ₐ[K] E) (x : L), (r g x : Ω) = g ⟨x.1, x.2.1⟩) ∧ Function.Surjective r := by
    let _ : Algebra L E := (inclusion (inf_le_left : L ≤ E)).toAlgebra
    have : IsScalarTower K L E := .of_algebraMap_eq fun _ => rfl
    exact ⟨restrictNormalHom L, x49 (A := L) (B := E) fun _ => rfl,
      restrictNormalHom_surjective E⟩
  obtain ⟨rLF, rcLF, hrLFs⟩ : ∃ r : (F ≃ₐ[K] F) →* L ≃ₐ[K] L,
      (∀ (g : F ≃ₐ[K] F) (x : L), (r g x : Ω) = g ⟨x.1, x.2.2⟩) ∧ Function.Surjective r := by
    let _ : Algebra L F := (inclusion (inf_le_right : L ≤ F)).toAlgebra
    have : IsScalarTower K L F := .of_algebraMap_eq fun _ => rfl
    exact ⟨restrictNormalHom L, x49 (A := L) (B := F) fun _ => rfl,
      restrictNormalHom_surjective F⟩
  let H0 := (inclusion hKF).fieldRange.fixingSubgroup
  let N := (rLF.ker.comap H0.subtype).map l
  have : N.Normal := Subgroup.Normal.map (Subgroup.Normal.comap inferInstance _) l hψs
  let j := (mk' N).comp l
  have hwd {a b : H0} (e : rLF a.1 = rLF b.1) : j a = j b := eq_of_inv_mul_eq_one <| by
    rw [← map_inv, ← map_mul]; exact (eq_one_iff _).mpr
      ⟨a⁻¹ * b, show rLF (a.1⁻¹ * b.1) = 1 by rw [map_mul, map_inv, inv_mul_eq_one, e], rfl⟩
  obtain ⟨sc, hsc, hsc1, hsc2⟩ : ∃ sc : ZpSemidirect p (p ^ (s + n)) →* ZpSemidirect p (p ^ s),
      Continuous sc ∧ (∀ x, (sc x).1 = (p : ℤ_[p]) ^ n * x.1) ∧ (∀ x, (sc x).2.1 = x.2.1) :=
    ⟨⟨⟨fun x => (p ^ n * x.1, ⟨x.2.1, dvd_trans (by
        rw [Nat.cast_pow, Nat.cast_pow]; exact pow_dvd_pow _ (Nat.le_add_right s n)) x.2.2⟩),
      Prod.ext (mul_zero _) rfl⟩, fun x y => Prod.ext
      (by change _ * (x.1 + x.2.1 * y.1) = _ + x.2.1 * _; rw [mul_add, mul_left_comm]) rfl⟩,
     (continuous_const.mul continuous_fst).prodMk
       ((continuous_subtype_val.comp continuous_snd).subtype_mk _), fun _ => rfl, fun _ => rfl⟩
  let qL := rLE.comp (iso.symm.toMonoidHom.comp sc)
  have hlf x : ∃ a : H0, rLF a.1 = qL x :=
    let ⟨g, hg⟩ := hrLFs (qL x)
    ⟨⟨g, by
      rintro ⟨_, z, rfl⟩; refine ext <| (rcLF g ⟨z.1, hKs z.2, hKF z.2⟩).symm.trans ?_
      rw [show rLF g = rLE (iso.symm (sc x)) from hg]
      exact (rcLE _ _).trans <| congrArg (·.1) <| ((hiso _).mpr (by
        rw [iso.apply_symm_apply, hsc1, hsc2]
        exact ⟨dvd_mul_right _ _, by exact_mod_cast x.2.2⟩))
        ⟨z.1, hKs z.2⟩ z.2⟩, hg⟩
  let fn x := (hlf x).choose; have hsp x := (hlf x).choose_spec
  let f : ZpSemidirect p (p ^ (s + n)) →* P ⧸ N := ⟨⟨fun x => j (fn x),
      (hwd (b := 1) ((hsp 1).trans ((map_one qL).trans (map_one rLF).symm))).trans (map_one j)⟩,
    fun x y => (hwd (b := fn x * fn y) <| (hsp _).trans <| by
      rw [map_mul qL, ← hsp x, ← hsp y, ← map_mul]; rfl).trans (map_mul j ..)⟩
  have _ := (ofInjectiveField (inclusion (inf_le_right : L ≤ F))
    ).symm.toLinearEquiv.finiteDimensional
  have hle := x82 p hodd (by omega)
    (fun q => let ⟨_, h⟩ := mk_surjective q; h ▸ by rw [← mk_pow, hPe]; rfl) f <|
    Subgroup.isOpen_mono (H₁ := (inclusion (inf_le_left : L ≤ E)).fieldRange.fixingSubgroup.comap
      (iso.symm.toMonoidHom.comp sc))
      (fun x hx => (hwd (b := 1) <| (hsp x).trans <| (AlgEquiv.ext fun z =>
        ext ((rcLE _ z).trans (congrArg (·.1) (hx ⟨_, z, rfl⟩)))).trans (map_one rLF).symm).trans
        (map_one j))
      ((iso.symm.continuous.comp hsc).isOpen_preimage _ (x21 (inf_le_left : L ≤ E)))
  rw [show f.range = ⊤ from top_unique fun q _ => by
    obtain ⟨a, rfl⟩ := (mk'_surjective N).comp hψs q
    obtain ⟨k, hts⟩ := hrLEs (rLF a.1)
    obtain ⟨⟨c, hc⟩, hu⟩ := (hiso k).mp fun x hx => ext <| (rcLE k ⟨x.1, x.2, hKF hx⟩).symm.trans <|
        (congrArg (fun g : L ≃ₐ[K] L => (g _).1) hts).trans <|
          (rcLF a.1 _).trans (congrArg (·.1) (a.2 ⟨_, ⟨x.1, hx⟩, rfl⟩))
    let x : ZpSemidirect p (p ^ (s + n)) := (c, ⟨(iso k).2.1, by rwa [Nat.cast_pow]⟩)
    exact ⟨x, hwd <| (hsp x).trans <| (congrArg rLE <| iso.injective <|
      (iso.apply_symm_apply (sc x)).trans
        (Prod.ext ((hsc1 x).trans hc.symm) (ext (hsc2 x)) : sc x = _)).trans hts⟩,
    Subgroup.card_top] at hle
  let K0 : Set (M ≃ₐ[K] M) := {σ | ∀ α : M, α.1 ∈ E → σ α = α}
  have hyK i : y i ∈ K0 := by
    rw [show K0 = _ from hy.symm]; refine _root_.subset_closure ?_
    cases b; exacts [subset_closure ⟨i, rfl⟩, Subgroup.subset_normalClosure ⟨i, rfl⟩]
  let H := H0.comap rF; let θ := l.comp ((rF.comp H.subtype).codRestrict H0 (·.2))
  let yH (i : Fin r) : H := ⟨y i, by
    rintro ⟨_, z, rfl⟩; exact ext ((rcF _ _).trans (congrArg (·.1) (hyK i _ (hKs z.2))))⟩
  let yC (i : Fin r) : center P := ⟨θ (yH i), hZc _ fun x hx =>
    ext ((rcF (y i) x).trans (congrArg (·.1) (hyK i _ hx)))⟩
  let C := (closure (range yC)).map (center P).subtype
  let T := (C.comap θ).map H.subtype
  have hsub : K0 ⊆ T := (show K0 = _ from hy.symm) ▸ closure_minimal (by
      have hi : range y ⊆ T := Set.range_subset_iff.mpr fun i =>
        ⟨yH i, ⟨yC i, subset_closure ⟨i, rfl⟩, rfl⟩, rfl⟩
      cases b
      · exact (closure_le T).mpr hi
      exact fun _ => x3b (fun _ => (hi ·)) (one_mem T)
        (fun g _ _ ⟨u, ⟨c, hc, e⟩, hu⟩ => hu ▸ let gH : H := ⟨g, x71 hKF (hb rfl) (rF g)⟩
          ⟨gH * u * gH⁻¹, ⟨c, hc, by
            change c.1 = _ at e ⊢; rw [map_mul, map_mul, map_inv, ← e, mem_center_iff.mp c.2,
              mul_inv_cancel_right]⟩, rfl⟩) (fun _ _ _ _ => mul_mem) (fun _ _ => inv_mem))
    (T.isClosed_of_isOpen <| Subgroup.isOpen_mono (fun g hg => by
      have h1 : rF g = 1 := AlgEquiv.ext fun x =>
        ext ((rcF g x).trans (congrArg (·.1) (hg ⟨_, x, rfl⟩)))
      let gH : H := ⟨g, show rF g ∈ H0 from h1.symm ▸ H0.one_mem⟩
      exact ⟨gH, show θ gH ∈ C by
        rw [show θ gH = l 1 from congrArg l (ext h1), map_one]; exact C.one_mem, rfl⟩)
      (x21 hFM))
  let _ : CommGroup (center P) := { (inferInstance : Group _) with
    mul_comm := fun a b => ext (mem_center_iff.mp b.2 a.1) }
  have hNC : card N ≤ p ^ r := by
    refine (Nat.card_mono (C : Set P).toFinite ?_).trans <| (Nat.card_image_le (Set.toFinite _)
      ).trans (x0a (fun z => ext (hPe z.1)) hp.out.pos yC)
    rintro _ ⟨a, ha : rLF a.1 = 1, rfl⟩; let J := iE.fieldRange.fixingSubgroup.map rF
    obtain ⟨t, hgs, he⟩ : a.1 ∈ J := by
      rw [← fixingSubgroup_fixedField J]; rintro ⟨z, hz⟩
      obtain ⟨w, hw⟩ := (InfiniteGalois.fixedField_fixingSubgroup iE.fieldRange).le (fun ⟨t, hgs⟩ =>
        ext ((rcF t z).symm.trans (congrArg (·.1) (hz ⟨_, t, hgs, rfl⟩))) : inclusion hFM z ∈ _)
      exact ext <| (rcLF a.1 ⟨z.1, (congrArg (·.1) hw : w.1 = z.1) ▸ w.2, z.2⟩
        ).symm.trans (by rw [ha]; rfl)
    obtain ⟨k, hC, hu⟩ := hsub fun z hz => hgs ⟨z, ⟨z.1, hz⟩, rfl⟩
    exact (congrArg l (ext ((congrArg rF hu).trans he)) : θ k = l a) ▸ hC
  exact ((Nat.pow_lt_pow_right hp.out.one_lt (r + 2).lt_succ_self).trans_le hPc).not_ge <| by
    rw [← Subgroup.card_mul_index N, Subgroup.index_eq_card, pow_add]; exact Nat.mul_le_mul hNC hle

/-- If `ϖ ∈ N_{K(ζ^{1/p})/K}(K(ζ^{1/p})ˣ)`, `kummerKer p K ϖ` needs `> d` normal generators. -/
theorem norm_uniformizer_heisenberg_obstruction (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ζ : K} (hζ : IsPrimitiveRoot ζ (pPowerRootsCard p K))
    {ξ : AlgebraicClosure K} (hξ : ξ ^ p = algebraMap K (AlgebraicClosure K) ζ)
    {ϖ : K} (hϖ : IsUniformizer p K ϖ)
    (hnorm : ∃ α : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
      α ≠ 0 ∧ Algebra.norm K α = ϖ) :
    ¬ IsClosedNormalGenByLe (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ)
        (Module.finrank ℚ_[p] K) ∧
    ¬ HasEquivariantDemushkinBasis p K ϖ := by
  suffices hno : ¬ IsClosedNormalGenByLe _ (kummerKer p K ϖ) (finrank ℚ_[p] K) from
    ⟨hno, fun ⟨x, _, _, hk⟩ => hno ⟨fun i => x i.succ.succ, hk⟩⟩
  rintro ⟨y, hy⟩; let R := AlgebraicClosure K; let d := finrank ℚ_[p] K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨s, hs, hq_eq, _, Ks, hst, hkle, hkn, iso, hiso, _⟩ := x4d p hodd K hq hϖ
  obtain ⟨_, r0, _, hq', h0z, hnp0, _⟩ := x50 p K hq
  rw [hq_eq] at hζ hq'; obtain rfl := Nat.pow_right_injective hp.out.one_lt hq'
  obtain ⟨hv0, hw1⟩ := (q14 p K ϖ).mp hϖ
  have hr_np z (hz : z ^ p = ζ) : False := let ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one h0z.pow_eq_one
    hnp0 (z ^ k) (by rw [← pow_mul, mul_comm, pow_mul, hz, hk])
  have hr1 := w0b hp.out hs hζ
  have hnpϖ := x41 s hζ.pow_eq_one hv0 hw1
  obtain ⟨w, hw⟩ := exists_pow_nat_eq (algebraMap K R ϖ) hp.out.pos
  obtain ⟨E, hLE, hEf, hEn, f, hfc⟩ := (heisenberg_kummer_iff_isNorm p hodd K hr1 hr_np
    (fun r z h => hnpϖ r z (mul_comm ϖ _ ▸ h)) hξ hw).mpr hnorm
  have _ := hEf; have _ := hEn; have _ : IsGalois K E := .mk
  let uz := Units.mk0 ζ (hζ.ne_zero (pow_ne_zero s hp.out.ne_zero)); let uw := Units.mk0 ϖ hv0
  let gA (i : Fin 2) : Kˣ ⧸ kthPowerSubgroup p K := if i = 0 then mk uz else mk uw
  let A := closure (range gA)
  obtain ⟨c, r, hci, hr⟩ := x11 (R := R) A (local_kummer_rank_eq p K hodd hq)
    (x0a x83 hp.out.pos gA)
  have hEA (b : Kˣ) : (∃ z : E, z ^ p = algebraMap K E b) → mk b ∈ A := fun ⟨z, hzp⟩ => by
    let l := x73 hr1 (x18 b.ne_zero hzp) hzp
    obtain ⟨y12, hy12⟩ := (InfiniteGalois.fixedField_fixingSubgroup (inclusion hLE).fieldRange).le
      (show z ∈ _ from fun ⟨g, hg⟩ => by
        obtain ⟨h1, h2⟩ := (hfc g).mp fun x hx => hg ⟨x, ⟨x.1, hx⟩, rfl⟩
        let u : HeisenbergFp p := ((f g).2.2, 0, 0); let v : HeisenbergFp p := (0, 1, 0)
        have he : f g = u * v * u⁻¹ * v⁻¹ := Prod.ext
          (h1.trans (by change (0 : ZMod p) = u.1 + 0 + -u.1 + -0
                        rw [add_zero, neg_zero, add_zero, add_neg_cancel])) (Prod.ext
          (h2.trans (by change (0 : ZMod p) = 0 + 1 + -0 + -1
                        rw [zero_add, neg_zero, add_zero, add_neg_cancel]))
          (by change u.1 = 0 + 0 + u.1 * 1 + (-0 + _ * 0) + _ * -0 +
                (-0 + 0 * 1) + (u.1 + 0 + -u.1) * -1
              simp only [zero_add, add_zero, neg_zero, mul_zero, zero_mul, mul_one,
                add_neg_cancel]))
        have hl1 : l.1 g = 1 := by
          rw [← f.symm_apply_apply g, he]
          simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
        change g z = z; rw [l.2 g, hl1, toAdd_one, val_zero, pow_zero, map_one, one_mul])
    let Kx := adjoin K ({ξ} : Set R)
    have _ := finite_of_finrank_pos ((q21 hp.out hr1 hr_np hξ).1 ▸ hp.out.pos)
    obtain ⟨r2, _, y1, hy1⟩ := w02 (hr1.map_of_injective (algebraMap K Kx).injective)
      (w03 b.ne_zero) (fun t ht =>
        let ⟨k, _, c0, hc0⟩ := w02 hr1 hv0 hr_np hξ t ht; hnpϖ k c0 hc0) hw
      ((q3a (adjoin Kx ({w} : Set R)) _
        (by rw [restrictScalars_adjoin_eq_sup, ← adjoin_union, Set.singleton_union])).symm y12)
      (ext ((congrArg (· ^ p) (congrArg (·.1) hy12)).trans (congrArg (·.1) hzp)))
    obtain ⟨r1, _, c0, hc0⟩ := w02 hr1 (mul_ne_zero b.ne_zero (pow_ne_zero r2 hv0)) hr_np hξ
      y1 (by rw [map_mul, map_pow]; exact hy1)
    let qK := mk' (kthPowerSubgroup p K)
    have h1 : qK b * (qK uw ^ r2 * qK uz ^ r1) = 1 := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
      exact x58 (p := p) (by
        change c0 ^ p = b.1 * (ϖ ^ r2 * ζ ^ r1); exact hc0.trans (mul_assoc _ _ _))
    exact (eq_inv_of_mul_eq_one_left h1 : mk b = _) ▸ A.inv_mem (A.mul_mem
      (A.pow_mem (subset_closure ⟨1, rfl⟩) r2) (A.pow_mem (subset_closure ⟨0, rfl⟩) r1))
  obtain ⟨hFf, hFn, I, hI⟩ := w1f hr1 E A hEA c hci r hr
  let F := E ⊔ adjoin K (range r); have _ := hFf; have _ := hFn; have _ := hkn
  let Θ := I.trans (f.prodCongr (.refl _))
  have _ := Nat.finite_of_card_ne_zero (pr_06 p ▸ pow_ne_zero 3 hp.out.ne_zero)
  have hPc : card (HeisenbergFp p × (Fin d → Multiplicative (ZMod p))) = p ^ (d + 3) := by
    rw [Nat.card_prod, pr_06, Nat.card_pi, pow_add, mul_comm]
    simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have _ := (hst 0).2.1; have hKb : Ks 0 = ⊥ := finrank_eq_one_iff.mp (hst 0).2.2.2
  have : Normal K (maxProPExt p K) := q25 p K
  exact x9c (M := maxProPExt p K) hodd hs hq_eq
    (le_sSup ⟨hFf, hFn, .of_card (by rw [Nat.card_congr Θ.toEquiv, hPc])⟩)
    (hst 0).1 (show Ks 0 ≤ F from hKb.symm ▸ bot_le) hkle iso (hiso 0) hPc.ge
    (fun g => Prod.ext (hFp_p p hodd g.1) (funext fun i => x37 (g.2 i)))
    (Θ.toMonoidHom.comp (Subgroup.subtype _))
    (fun q => ⟨⟨Θ.symm q, x71 _ hKb _⟩, Θ.apply_symm_apply q⟩)
    (fun g hgf => mem_center_iff.mpr fun t => Prod.ext
      (mem_center_iff.mp (pr_07 p <| (hfc _).mp fun x hx =>
        ext <| (hI g.1 x).trans <| congrArg (·.1) <|
          hgf ⟨x.1, (le_sup_left : E ≤ F) x.2⟩ <| (w17 (subset_adjoin K _ ⟨s + 1, .inl (by
              rw [pow_succ', pow_mul, hξ, ← map_pow, hζ.pow_eq_one, map_one])⟩)
            (subset_adjoin K _ ⟨1, .inr (by rwa [pow_one])⟩) : _ ≤ kummerExt p K ϖ) hx) t.1)
      (mul_comm t.2 _)) y true (fun _ => hKb) hy

/-- `kummerKer p K ϖ` is never topologically finitely generated for odd `p` and `q > 1`. -/
theorem kummer_kernel_not_topologically_fg (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ¬ IsTopologicallyFGSet (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ) := by
  rintro ⟨r, y, hy⟩; let R := AlgebraicClosure K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨s, hs, hq_eq, _, Ks, hst, hkle, hkn, iso, hiso, _⟩ := x4d p hodd K hq hϖ
  let n := r + 1; let Kn := Ks n; obtain ⟨hKn_k, hKn_f, hKn_n, hKn_d⟩ := hst n
  have _ := hKn_f; have _ := hKn_n; have _ := hkn
  let algKn : Algebra ℚ_[p] Kn := ((algebraMap K Kn).comp (algebraMap ℚ_[p] K)).toAlgebra
  let _ : Module ℚ_[p] Kn := algKn.toModule
  have : IsScalarTower ℚ_[p] K Kn := .of_algebraMap_eq fun _ => rfl
  have hfKn : @FiniteDimensional ℚ_[p] Kn _ _ algKn.toModule := Module.Finite.trans K Kn
  let D := @finrank ℚ_[p] Kn _ _ algKn.toModule
  have hD : r < D := r.lt_succ_self.trans_le <| ((by omega : n ≤ 2 * n).trans
    (Nat.lt_pow_self hp.out.one_lt).le).trans <| by
      have := Module.Free.of_divisionRing ℚ_[p] K; have := Module.Free.of_divisionRing K Kn
      rw [show D = _ from (finrank_mul_finrank ℚ_[p] K Kn).symm, hKn_d]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  obtain ⟨_, r0, hs0, _, h0z, _⟩ := x50 p K hq
  have hζ1 := (w0b hp.out hs0 h0z).map_of_injective (algebraMap K Kn).injective
  have hqKn : 1 < pPowerRootsCard p Kn := by
    let S : Set Kn := {x | ∃ k, x ^ p ^ k = 1}
    have : Finite S := (((X : Kn[X]) ^ p ^ D - 1).rootSet_finite Kn).subset fun x ⟨_, hk⟩ => by
      rw [mem_rootSet_of_ne (by
        rw [← map_one (C : Kn →+* Kn[X])]
        exact X_pow_sub_C_ne_zero (pow_pos hp.out.pos D) (1 : Kn))]
      obtain ⟨_ | j, _, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hk)
      · rw [orderOf_eq_one_iff.mp hj, map_sub, map_pow, map_one, aeval_X, one_pow, sub_self]
      have hjD : j < D := (Nat.lt_pow_self hp.out.one_lt).trans_le <|
        (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.out.one_lt)).trans
          (@x4a p hp hodd (j + 1) (by omega) Kn _ algKn hfKn x
            (hj ▸ IsPrimitiveRoot.orderOf x))
      rw [map_sub, map_pow, map_one, aeval_X,
        orderOf_dvd_iff_pow_eq_one.mp (hj ▸ pow_dvd_pow p hjD), sub_self]
    have : Nontrivial S := ⟨⟨1, 0, one_pow _⟩, ⟨_, 1, (pow_one p).symm ▸ hζ1.pow_eq_one⟩,
      fun h => hζ1.ne_one hp.out.one_lt (congrArg (·.1) h).symm⟩
    exact Finite.one_lt_card
  obtain ⟨c, rn, hci, hrn⟩ := x11 (R := R) (k := 0) ⊥
    (@local_kummer_rank_eq p hp Kn _ algKn hfKn hodd hqKn) (by rw [Subgroup.card_bot, pow_zero])
  let M : IntermediateField Kn R := ⊥ ⊔ adjoin Kn (range rn); let MK := M.restrictScalars K
  obtain ⟨hMf, hMn, In, _⟩ := w1f hζ1 ⊥ ⊥ (fun _ ⟨z, hz⟩ =>
    let ⟨c0, hc0⟩ := mem_bot.mp z.2; x58 <| (algebraMap Kn R).injective
      (by rw [map_pow, hc0]; exact congrArg (·.1) hz)) c hci rn hrn
  have _ := hMf; have _ := hMn; let F := normalClosure K MK R
  have : FiniteDimensional K MK := show FiniteDimensional K M from Module.Finite.trans Kn M
  have _ := normalClosure.is_finiteDimensional K MK R; have _ := normalClosure.normal K MK R
  have : IsGalois K F := .mk; have hKM : Kn ≤ MK := fun x hx => M.algebraMap_mem ⟨x, hx⟩
  have hKF := hKM.trans (le_normalClosure MK); let KnF := (inclusion hKF).fieldRange
  let _ : Algebra Kn F := (inclusion hKF).toAlgebra
  have : IsScalarTower K Kn F := .of_algebraMap_eq fun _ => rfl
  have _ := Normal.tower_top_of_normal K Kn F; let _ : Algebra M F :=
    (inclusion (le_normalClosure MK)).toAlgebra
  have : IsScalarTower Kn M F := .of_algebraMap_eq fun _ => rfl
  let fk : KnF.fixingSubgroup →* (F ≃ₐ[Kn] F) :=
    ⟨⟨fun g => { g.1.toRingEquiv with commutes' := fun z => g.2 ⟨_, z, rfl⟩ }, rfl⟩, fun _ _ => rfl⟩
  have hpg : IsPGroup p (F ≃ₐ[K] F) := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (show IsPGroup p KnF.fixingSubgroup from fun g => ⟨1, by
      rw [pow_one]; refine ext <| AlgEquiv.ext fun z =>
        x74 (σ := (g ^ p).1) ((normalClosure_def' MK).le.trans <| iSup_le fun f => ?_) z.2
      have hfF : MK.map f ≤ F := (le_iSup (MK.map ·) f).trans (normalClosure_def' MK).ge
      have hfK : Kn.map f ≤ Kn := normal_iff_forall_map_le.mp hKn_n f
      refine (map_mono f (show MK = Kn ⊔ adjoin K (range rn) by
        change (⊥ ⊔ adjoin Kn (range rn)).restrictScalars K = _
        rw [bot_sup_eq, restrictScalars_adjoin_eq_sup]).le).trans ?_
      rw [IntermediateField.map_sup, adjoin_map]
      refine sup_le (hfK.trans fun x hx => ⟨⟨x, hKF hx⟩, (g ^ p).2 ⟨_, ⟨x, hx⟩, rfl⟩, rfl⟩)
        (adjoin_le_iff.mpr <| Set.image_subset_iff.mpr <| Set.range_subset_iff.mpr fun i => ?_)
      let y : F := ⟨f (rn i), hfF ⟨_, (le_sup_right : _ ≤ M) (subset_adjoin Kn _ ⟨i, rfl⟩), rfl⟩⟩
      refine ⟨y, show (fk (g ^ p)) y = y from ?_, rfl⟩
      rcases eq_or_ne y 0 with h0 | h0
      · rw [h0, map_zero]
      let l := x73 hζ1 h0 (ext
        ((map_pow f _ p).symm.trans (congrArg f (hrn i))) :
          y ^ p = algebraMap Kn F ⟨f (c i).1.1, hfK ⟨_, (c i).1.2, rfl⟩⟩)
      rw [l.2, show l.1 _ = 1 by rw [map_pow fk, map_pow l.1, x37], toAdd_one, val_zero,
        pow_zero, map_one, one_mul]⟩)
    exact .of_card (by
      have := Module.Free.of_divisionRing K KnF; have := Module.Free.of_divisionRing KnF F
      have := Module.Free.of_divisionRing K Kn; have := Module.Free.of_divisionRing K F
      rw [card_aut_eq_finrank, ← finrank_mul_finrank K KnF F, show finrank K KnF = p ^ (2 * n) from
          (ofInjectiveField (inclusion hKF)).symm.toLinearEquiv.finrank_eq.trans hKn_d,
        ← card_fixingSubgroup_eq_finrank, ha, ← pow_add])
  have : Normal K (maxProPExt p K) := q25 p K
  exact x9c (M := maxProPExt p K) hodd hs hq_eq (le_sSup ⟨‹_›, ‹_›, hpg⟩) hKn_k hKF hkle iso
    (hiso n)
    (by rw [Nat.card_pi]; simpa [D] using Nat.pow_le_pow_right hp.out.pos (by omega))
    (fun q => funext fun i => x37 (q i))
    (((MonoidHom.snd _ _).comp In.toMonoidHom).comp ((restrictNormalHom M).comp fk))
    ((Prod.snd_surjective.comp In.surjective).comp <| (restrictNormalHom_surjective F).comp
      fun t => ⟨⟨t.restrictScalars K, by rintro ⟨_, z, rfl⟩; exact t.commutes z⟩, rfl⟩)
    (fun _ _ => mem_center_iff.mpr (mul_comm · _)) y false Bool.noConfusion hy

/-- Cyclotomic counterexample `K = ℚ_[p](ζ_{p^s})` with uniformizer `ϖ = 1 - ζ_{p^s}` (`p` odd). -/
theorem cyclotomic_padic_counterexample (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
      (_ : FiniteDimensional ℚ_[p] K) (ϖ : K), Module.finrank ℚ_[p] K = p ^ (s - 1) * (p - 1) ∧
      pPowerRootsCard p K = p ^ s ∧
      1 < pPowerRootsCard p K ∧
      IsUniformizer p K ϖ ∧
      ¬ IsClosedNormalGenByLe (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ)
          (Module.finrank ℚ_[p] K) ∧
      ¬ HasEquivariantDemushkinBasis p K ϖ ∧
      ¬ IsTopologicallyFGSet (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ) := by
  let R := AlgebraicClosure ℚ_[p]
  obtain ⟨v1, h0⟩ := exists_root (∑ j ∈ Finset.range p, (X : R[X]) ^ j) <| ne_of_gt <|
    natDegree_pos_iff_degree_pos.mp <| (Nat.sub_pos_of_lt hp.out.one_lt).trans_le <|
      le_natDegree_of_ne_zero (by simp [finsetSum_coeff, hp.out.pos])
  have hsm : ∑ j ∈ Finset.range p, v1 ^ j = 0 := by
    simpa only [IsRoot.def, eval_finsetSum,
      eval_pow, eval_X] using h0
  obtain ⟨ch, _, _, hcp⟩ := x0f (p := p) v1; let r0 := ch (s - 1)
  have h0z : IsPrimitiveRoot r0 (p ^ s) := Nat.sub_add_cancel hs ▸ x26 hp.out
    (by rw [pow_succ, pow_mul, hcp]; exact sub_eq_zero.mp (by rw [← geom_sum_mul, hsm, zero_mul]))
    fun h1 => hp.out.ne_zero (by rw [hcp] at h1; simpa [h1] using hsm)
  let K := adjoin ℚ_[p] ({r0} : Set R); let r : K := ⟨r0, mem_adjoin_simple_self ℚ_[p] r0⟩
  have hi : IsIntegral ℚ_[p] r0 := ⟨X ^ p ^ s - 1, monic_X_pow_sub_C _
    (pow_ne_zero s hp.out.ne_zero), by simp [h0z.pow_eq_one]⟩
  have hζ : IsPrimitiveRoot r (p ^ s) :=
    (IsPrimitiveRoot.map_iff_of_injective K.val.injective).mp h0z
  have hg : Algebra.adjoin ℚ_[p] ({r} : Set K) = ⊤ := top_unique fun x _ => by
    have hx : (x : R) ∈ Algebra.adjoin ℚ_[p] {r0} :=
      adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic ▸ x.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢; obtain ⟨Q, hQ⟩ := hx
    exact ⟨Q, ext ((Q.hom_eval₂ _ K.val.toRingHom r).trans hQ)⟩
  have _ := adjoin.finiteDimensional hi
  obtain ⟨hd, _, _, _, _, hu, hqe⟩ := w04 p hodd hs K hζ hg
  have hq : 1 < pPowerRootsCard p K := hqe ▸ one_lt_pow₀ hp.out.one_lt (by omega)
  obtain ⟨_, hξ⟩ := exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) r) hp.out.pos
  obtain ⟨h1, h2⟩ := norm_uniformizer_heisenberg_obstruction p hodd K hq (hqe ▸ hζ) hξ hu (by
    simpa using ((cyclotomic_uniformizer_norm_dichotomy p hodd hs K hζ hg hξ).2 0).2)
  exact ⟨K, inferInstance, _, hd, hqe, hq, hu, h1, h2,
    kummer_kernel_not_topologically_fg p hodd K hq hu⟩

/-- Disproof of the equivariant Demushkin presentation conjecture for local pro-`p` groups. -/
theorem mathoverflow_512667 :
    ¬ (∀ (p : ℕ) [Fact p.Prime], Odd p →
      ∀ (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K],
        let d := Module.finrank ℚ_[p] K
        let q := pPowerRootsCard p K
        1 < q →
        ∀ (ϖ : K), IsUniformizer p K ϖ →
          let G := (maxProPExt p K ≃ₐ[K] maxProPExt p K)
          ∃ x : Fin (d + 2) → G, (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
            demushkinRelator q d x = 1 ∧
            ((Subgroup.normalClosure
              (Set.range (fun i : Fin d => x i.succ.succ))).topologicalClosure : Set G) =
                kummerKer p K ϖ) := by
  intro hall; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K, _, ϖ, _, _, hq, hϖ, _, hnb, _⟩ :=
    cyclotomic_padic_counterexample 3 ⟨1, rfl⟩ (s := 1) le_rfl
  exact hnb (hall 3 ⟨1, rfl⟩ K hq ϖ hϖ)

end ArithmeticObstruction

section QCentralSeries
open scoped commutatorElement
open Subgroup QuotientGroup
open FreeGroup (lift of ext_hom lift_apply_of)
private lemma q08 {H : Type*} [Group H] (a b : H) : (groupComm a b)⁻¹ = groupComm b a := by
  simp only [groupComm, mul_assoc, mul_inv_rev, inv_inv]
private lemma cj_gC {H : Type*} [Group H] (a b : H) :
    b⁻¹ * a * b = a * groupComm a b := by simp only [mul_assoc, groupComm, mul_inv_cancel_left]
private lemma q0b {H : Type*} [Group H] (a b c : H) :
    groupComm a (b * c) = groupComm a c * (c⁻¹ * groupComm a b * c) := by
  simp only [groupComm, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
private lemma pr_21 {H : Type*} [Group H] (a b c : H) :
    groupComm (a * b) c = (b⁻¹ * groupComm a c * b) * groupComm b c := by
  simp only [groupComm, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
private lemma q39 {H : Type*} [Group H] {M : Subgroup H} [M.Normal] {a b : H}
    (h : groupComm a b ∈ M) : Commute (mk' M a) (mk' M b) :=
  (eq_of_inv_mul_eq_one (by
    simpa only [mk'_apply, mul_inv_rev, mul_assoc, groupComm, mk_mul,
      mk_inv] using (eq_one_iff _).mpr h)).symm
private lemma x20 {H : Type*} [Group H] {M : Subgroup H} [hM : M.Normal] (x : H)
    {s : Set H} (hs : ∀ z ∈ s, groupComm x z ∈ M) {y : H} (hy : y ∈ closure s) :
    groupComm x y ∈ M := closure_induction hs (by
        simp only [groupComm, inv_one, mul_one, inv_mul_cancel, one_mem])
  (fun u v _ _ hu hv => q0b x u v ▸ mul_mem hv (by simpa only [inv_inv] using hM.conj_mem _ hu v⁻¹))
  (fun u _ hu => (by
      simp only [groupComm, inv_inv, mul_assoc, mul_inv_rev,
      mul_inv_cancel_left] : groupComm x u⁻¹ = u * (groupComm x u)⁻¹ * u⁻¹) ▸
    hM.conj_mem _ (inv_mem hu) u) hy

/-- Descending `q`-central series of `H`. -/
def qCentral (q : ℕ) (H : Type*) [Group H] : ℕ → Subgroup H
  | 0 => ⊤
  | k + 1 => Subgroup.closure
      ({g : H | ∃ x ∈ qCentral q H k, g = x ^ q} ∪
       {g : H | ∃ (a : H) (x : H), x ∈ qCentral q H k ∧ g = groupComm a x})
private lemma q17 {q : ℕ} {H : Type*} [Group H] {k : ℕ} {x : H}
    (hx : x ∈ qCentral q H k) : x ^ q ∈ qCentral q H (k + 1) := subset_closure (.inl ⟨x, hx, rfl⟩)
private lemma q34 {q : ℕ} {H : Type*} [Group H] {k : ℕ} (a : H) {x : H}
    (hx : x ∈ qCentral q H k) : groupComm a x ∈ qCentral q H (k + 1) :=
  subset_closure (.inr ⟨a, x, hx, rfl⟩)
private lemma gC_L {q k : ℕ} {H : Type*} [Group H] {x : H} (hx : x ∈ qCentral q H k)
    (y : H) : groupComm x y ∈ qCentral q H (k + 1) :=
  q08 y x ▸ inv_mem (q34 y hx)

instance qCentral_normal (q : ℕ) (H : Type*) [Group H] (k : ℕ) : (qCentral q H k).Normal :=
  Nat.recOn k (Subgroup.normal_of_characteristic ⊤) fun k hk => ⟨fun _ hn g => (Subgroup.closure_le
    (Subgroup.comap (MulAut.conj g).toMonoidHom (qCentral q H (k + 1)))).mpr (fun _ h => let φ :=
      (MulAut.conj g).toMonoidHom; h.elim (fun h => h.elim fun x => And.elim fun hx (he : _ = _) =>
        he.substr (Subgroup.mem_comap.mpr ((map_pow φ x q).substr (Subgroup.subset_closure (.inl
          ⟨φ x, hk.conj_mem x hx g, rfl⟩))))) fun h => h.elim fun a h => h.elim fun x => And.elim
        fun hx (he : _ = _) => he.substr <| show φ (groupComm a x) ∈ _ from Set.mem_of_eq_of_mem
          ((map_mul φ _ x).trans (congrArg (· * _) ((map_mul φ _ a).trans (congrArg (· * _)
            ((map_mul φ _ _).trans (congrArg₂ (· * ·) (map_inv φ a) (map_inv φ x)))))))
          (Subgroup.subset_closure (.inr ⟨φ a, φ x, hk.conj_mem x hx g, rfl⟩))) hn⟩
lemma qCentral_succ_le (q : ℕ) (H : Type*) [Group H] (k : ℕ) : qCentral q H (k + 1) ≤
    qCentral q H k := Nat.recOn k le_top fun _ ih => (Subgroup.closure_le _).mpr fun _ h =>
  Or.elim h (fun h => Exists.elim h fun _ => And.elim fun hx e => e ▸ Subgroup.subset_closure
    (.inl ⟨_, ih hx, rfl⟩)) fun h => Exists.elim h fun a h => Exists.elim h fun _ =>
      And.elim fun hx e => e ▸ Subgroup.subset_closure (.inr ⟨a, _, ih hx, rfl⟩)
private lemma x01 {q : ℕ} {H : Type*} [Group H] {a b : ℕ} (h : a ≤ b) :
    qCentral q H b ≤ qCentral q H a := by
  induction h with | refl => exact le_rfl | @step m _ ih => exact (qCentral_succ_le q H m).trans ih
private lemma m_qCl (q : ℕ) {G H : Type*} [Group G] [Group H] (f : G →* H) :
    ∀ k : ℕ, (qCentral q G k).map f ≤ qCentral q H k
  | 0 => le_top
  | k + 1 => by
    rw [map_le_iff_le_comap, qCentral, closure_le]; rintro _ (⟨x, hx, rfl⟩ | ⟨a, x, hx, rfl⟩)
    · simpa using q17 (m_qCl q f k ⟨x, hx, rfl⟩)
    · simpa [groupComm] using q34 (f a) (m_qCl q f k ⟨x, hx, rfl⟩)
private lemma x6d {H : Type*} [Group H] {q l : ℕ} (hq : Odd q) {M : Subgroup H} [M.Normal]
    {x u : H} (hc : groupComm u x ∈ qCentral q H l) (hm : qCentral q H (l + 1) ≤ M) :
    mk' M ((x * u) ^ q) = mk' M (x ^ q * u ^ q) := by
  let a := mk' M x; let b := mk' M u; let c := mk' M (groupComm u x)
  have h1 : Commute c a := q39 (hm (gC_L hc x))
  have h2 : Commute c b := q39 (hm (gC_L hc u))
  have hba : b * a = c * a * b := by
    rw [h1.eq, mul_assoc, h2.eq]; simp only [mk'_apply, groupComm, mul_assoc, mk_mul, mk_inv,
        mul_inv_cancel_left, b, a, c]
  have hsh k : b ^ k * a = c ^ k * a * b ^ k := by
    induction k with | zero => simp only [pow_zero, one_mul, mul_one] | succ k ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, ← mul_assoc, (h2.symm.pow_right k).eq,
        mul_assoc _ b, hba]; simp only [mul_assoc, pow_succ]
  have hpw m : (a * b) ^ m = c ^ m.choose 2 * a ^ m * b ^ m := by
    induction m with | zero => simp only [pow_zero, Nat.choose_zero_succ, mul_one] | succ m ih =>
      rw [pow_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm m, pow_add, pow_succ a,
        pow_succ b]; simp only [mul_assoc]; rw [← mul_assoc (b ^ m) a, hsh m]
      simp only [← mul_assoc]; rw [mul_assoc _ (a ^ m), ((h1.symm.pow_left m).pow_right m).eq]
      simp only [mul_assoc]
  obtain ⟨r, rfl⟩ := hq; change (a * b) ^ _ = a ^ _ * b ^ _
  rw [hpw, Nat.choose_two_right, Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _
    two_pos, pow_mul, ← map_pow, mk'_apply, (eq_one_iff _).mpr (hm (q17 hc)),
    one_pow, one_mul]
private lemma x40 {H : Type*} [Group H] {q l : ℕ} (hq : Odd q) {M : Subgroup H} [M.Normal]
    {x u : H} (hc : groupComm (groupComm u x) u ∈ qCentral q H l) (hm : qCentral q H (l + 1) ≤ M)
    (h : groupComm x u ^ q ∈ M) : groupComm x (u ^ q) ∈ M := by
  have he := x6d hq hc hm
  rw [← cj_gC, show (x⁻¹ * u * x) ^ q = x⁻¹ * u ^ q * x by
    simpa only [map_inv, MulAut.inv_apply, MulAut.conj_symm_apply]
        using (map_pow (MulAut.conj x⁻¹) u q).symm, cj_gC, map_mul, map_mul] at he
  rwa [← eq_one_iff, ← inv_eq_one, ← mk'_apply, ← map_inv, q08, mul_left_cancel he,
    ← q08 x u, inv_pow, map_inv, inv_eq_one, mk'_apply, eq_one_iff]
private lemma x3f {H : Type*} [Group H] {M : Subgroup H} [M.Normal] {a b c : H}
    (h1 : groupComm (groupComm a b⁻¹) c⁻¹ ∈ M) (h2 : groupComm (groupComm c⁻¹ a⁻¹) b ∈ M) :
    groupComm (groupComm b c) a ∈ M := (eq_one_iff _).mp (by
  simpa only [show ∀ u v : H, ⁅u, v⁆ = groupComm u⁻¹ v⁻¹ from fun _ _ => by
      simp only [commutatorElement_def, groupComm, inv_inv],
        q08, inv_inv, map_mul, map_inv, map_one,
    mk'_apply, (eq_one_iff _).mpr h1, (eq_one_iff _).mpr h2, mul_one, inv_mul_cancel_right,
    mul_inv_eq_one, mul_eq_left] using
    congrArg (mk' M) (conj_commutatorElement_left_commutatorElement_mul c b⁻¹ a⁻¹))
private lemma w0c {q : ℕ} (hq : Odd q) {H : Type*} [Group H] :
    ∀ N a b {x y : H}, x ∈ qCentral q H a → y ∈ qCentral q H b →
      groupComm x y ∈ qCentral q H (min N (a + b + 1))
  | 0, _, _, _, _, _, _ => trivial
  | N + 1, a, b, x, y, hx, hy => by
    induction b generalizing a x y with
    | zero => exact x01 (Nat.min_le_right ..) (gC_L hx y)
    | succ b ih =>
      refine x20 x (fun _ hw => ?_) hy; rcases hw with ⟨u, hu, rfl⟩ | ⟨c, u, hu, rfl⟩
      · have hv := w0c hq N b a hu hx
        exact x40 hq (w0c hq N _ b hv hu)
          (x01 (by omega)) (q08 u x ▸ inv_pow (groupComm u x) q ▸
            inv_mem (x01 (by omega) (q17 hv)))
      · exact q08 (groupComm c u) x ▸ inv_mem (x3f
          (x01 (by omega) (@ih (a + 1) _ _ (gC_L hx c⁻¹)
            (inv_mem hu))) (x01 (by omega) (gC_L
              (w0c hq N b a (inv_mem hu) (inv_mem hx)) c)))
private lemma gC_qC {q : ℕ} (hq : Odd q) {H : Type*} [Group H] {a b : ℕ}
    {x y : H} (hx : x ∈ qCentral q H a) (hy : y ∈ qCentral q H b) :
    groupComm x y ∈ qCentral q H (a + b + 1) := by
  simpa only [min_self] using w0c hq (a + b + 1) a b hx hy
private def fRet (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i : Fin n => if i.1 < 2 then FreeGroup.of i else 1
private def rStSb (q n k : ℕ) : Subgroup (FreeGroup (Fin n)) :=
  Subgroup.closure
    ({g | ∃ u ∈ qCentral q (FreeGroup (Fin n)) k ⊓ (fRet n).ker, g = u ^ q} ∪
     {g | ∃ (i : Fin n) (u : FreeGroup (Fin n)),
        u ∈ qCentral q (FreeGroup (Fin n)) k ⊓ (fRet n).ker ∧
        g = groupComm (FreeGroup.of i) u} ∪
     (qCentral q (FreeGroup (Fin n)) (k + 2) : Set (FreeGroup (Fin n))))
private lemma w1e (q n k : ℕ) : (rStSb q n k).Normal :=
  have hle : rStSb q n k ≤ qCentral q _ (k + 1) := (closure_le _).mpr (by
    rintro _ ((⟨_, hu, rfl⟩ | ⟨i, _, hu, rfl⟩) | hg)
    exacts [q17 hu.1, q34 (of i) hu.1,
      qCentral_succ_le q _ _ hg])
  ⟨fun r hr g => (show g * r * g⁻¹ = r * groupComm r g⁻¹ by
      simp only [mul_assoc, groupComm, inv_inv, mul_inv_cancel_left]) ▸
    mul_mem hr (subset_closure (.inr (gC_L (hle hr) g⁻¹)))⟩
private lemma q15 {q : ℕ} (hq : Odd q) (n : ℕ) :
    ∀ s r {w t}, w ∈ qCentral q _ r ⊓ (fRet n).ker → t ∈ qCentral q _ s →
      groupComm w t ∈ rStSb q n (r + s)
  | 0, r, w, t, hw, _ =>
    have _ := w1e q n r
    x20 w (Set.forall_mem_range.mpr fun i => q08 (of i) w ▸
        inv_mem (subset_closure (.inl (.inr ⟨i, w, hw, rfl⟩))))
        (FreeGroup.induction_on t (one_mem _) (fun i => subset_closure ⟨i, rfl⟩)
          (fun i _ => inv_mem (subset_closure ⟨i, rfl⟩)) fun _ _ => mul_mem)
  | s + 1, r, w, t, hw, ht => by
    have _ := w1e q n (r + (s + 1))
    have hK {u} (hu : u ∈ (fRet n).ker) (g) : groupComm u g ∈ (fRet n).ker := by
      simp [MonoidHom.mem_ker, groupComm, show fRet n _ = 1 from hu]
    refine x20 w (fun _ hg => ?_) ht; rcases hg with ⟨z, hz, rfl⟩ | ⟨b, z, hz, rfl⟩
    · exact x40 hq (gC_qC hq (gC_qC hq hz hw.1) hz)
        (fun _ h => subset_closure (.inr (x01 (by omega) h)))
        (subset_closure (.inl (.inl ⟨_, ⟨(by
            simpa only [coe_toSubmonoid, SetLike.mem_coe, add_assoc] using gC_qC hq hw.1 hz),
          hK hw.2 z⟩, rfl⟩)))
    · refine q08 (groupComm b z) w ▸ inv_mem (x3f ?_ ?_)
      · simpa [add_right_comm r 1 s, add_assoc] using q15 hq n s (r + 1)
          ⟨gC_L hw.1 b⁻¹, hK hw.2 b⁻¹⟩ (inv_mem hz)
      · have hzw : groupComm z⁻¹ w⁻¹ ∈ qCentral q _ (r + (s + 1)) := by
          simpa only [add_comm s r, add_assoc] using gC_qC hq (inv_mem hz) (inv_mem hw.1)
        exact q15 hq n 0 _ ⟨hzw, q08 w⁻¹ z⁻¹ ▸
          (fRet n).ker.inv_mem (hK ((fRet n).ker.inv_mem hw.2) z⁻¹)⟩ trivial
private lemma s4_qcRel {q : ℕ} (hq : Odd q) (n k : ℕ) :
    qCentral q (FreeGroup (Fin n)) (k + 1) ⊓ (fRet n).ker ≤ rStSb q n k := by
  let ρ := fRet n; let κ (w) := (ρ w)⁻¹ * w
  have _ := w1e q n k; let π := mk' (rStSb q n k)
  have h0 {u} (h : u ∈ rStSb q n k) : π u = 1 := (eq_one_iff _).mpr h
  have hK w : κ w ∈ ρ.ker := by
    change ρ ((ρ w)⁻¹ * w) = 1; rw [map_mul, map_inv, inv_mul_eq_one]
    exact DFunLike.congr_fun (ext_hom (f := ρ.comp ρ) (g := ρ) fun i => by
      change ρ (ρ _) = _; simp only [ρ, fRet, lift_apply_of]
      split_ifs with h; exacts [by rw [lift_apply_of, if_pos h], map_one _]) w
  have heq : qCentral q _ (k + 1) ≤ π.eqLocus (π.comp ρ) := (closure_le _).mpr fun _ h => by
    rcases h with ⟨x, hx, rfl⟩ | ⟨a, x, hx, rfl⟩ <;>
      have hρ := m_qCl q ρ k ⟨x, hx, rfl⟩ <;>
      have hκ : κ x ∈ qCentral q _ k ⊓ ρ.ker :=
        ⟨(qCentral q _ k).mul_mem ((qCentral q _ k).inv_mem hρ) hx, hK x⟩
    · have hm := x6d hq (M := rStSb q n k)
        (gC_L hκ.1 (ρ x)) fun _ h => subset_closure (.inr h)
      rwa [mul_inv_cancel_left, map_mul, h0 (subset_closure (.inl (.inl ⟨κ x, hκ, rfl⟩))),
        mul_one, ← map_pow ρ] at hm
    · let r := groupComm (ρ a) (ρ x)
      have cj {u} (g) (hu : π u = π r) : π (g⁻¹ * u * g) = π r := by
        rw [map_mul, map_mul, map_inv, hu, ← map_inv, ← map_mul, ← map_mul, cj_gC,
          map_mul, h0 (subset_closure (.inr (gC_L
            (q34 _ hρ) g))), mul_one]
      change π (groupComm a x) = π (ρ (groupComm a x))
      rw [show ρ (groupComm a x) = r by
          simp only [groupComm, map_mul, map_inv, r], ← mul_inv_cancel_left (ρ x) x,
        q0b, map_mul, h0 (q08 (κ x) a ▸
          inv_mem (q15 hq n 0 k hκ trivial)), one_mul]; refine cj _ ?_
      have ha : groupComm (κ a) (ρ x) ∈ rStSb q n k := by
        simpa only [zero_add] using q15 hq n k 0 ⟨trivial, hK a⟩ hρ
      rw [← mul_inv_cancel_left (ρ a) a, pr_21, map_mul, h0 ha, mul_one]; exact cj _ rfl
  exact fun w ⟨hw, hwK⟩ => (eq_one_iff w).mp
    ((heq hw).trans (by change π (ρ w) = 1; rw [show ρ w = 1 from hwK, map_one]))

end QCentralSeries

section ProPDemushkinLifting
open Subgroup
open QuotientGroup hiding lift
open Set hiding center
open FreeGroup (lift of ext_hom lift_apply_of)
private lemma x31 {p q : ℕ} (hd : p ∣ q) (H : Type*) [Group H] :
    ∀ k : ℕ, qCentral q H k ≤ qCentral p H k
  | 0 => le_rfl
  | k + 1 => (closure_le _).mpr fun _ h => by
      obtain ⟨r, rfl⟩ := hd; rcases h with ⟨x, hx, rfl⟩ | ⟨a, x, hx, rfl⟩
      · exact mul_comm p r ▸ pow_mul x r p ▸
          q17 (pow_mem (x31 ⟨r, rfl⟩ H k hx) r)
      · exact q34 a (x31 ⟨r, rfl⟩ H k hx)
private lemma x03 {p m : ℕ} [hp : Fact p.Prime] {Q : Type*} [Group Q]
    (hc : Nat.card Q = p ^ (m + 1)) : ∃ (z : Q) (_ : (zpowers z).Normal),
      z ∈ center Q ∧ z ^ p = 1 ∧ Nat.card (Q ⧸ zpowers z) = p ^ m := by
  have _ := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ hp.out.ne_zero)
  let _ := Fintype.ofFinite (center Q)
  obtain ⟨k, hk0, hk⟩ := IsPGroup.card_center_eq_prime_pow hc m.succ_pos
  obtain ⟨⟨z, hz⟩, ho⟩ := exists_prime_orderOf_dvd_card (G := center Q) p
    (by rw [← Nat.card_eq_fintype_card, hk]; exact dvd_pow_self p hk0.ne')
  have hm := card_mul_index (zpowers z)
  rw [Nat.card_zpowers, ← orderOf_mk z hz, ho, index_eq_card, hc, pow_succ'] at hm
  exact ⟨z, ⟨fun _ ⟨j, hj⟩ g => ⟨j, hj ▸ by rw [mem_center_iff.mp (zpow_mem hz j) g,
    mul_inv_cancel_right]⟩⟩, hz, congrArg Subtype.val (ho ▸ pow_orderOf_eq_one (⟨z, hz⟩ :
      center Q)), Nat.eq_of_mul_eq_mul_left hp.out.pos hm⟩
private lemma x4c {p : ℕ} [hp : Fact p.Prime] :
    ∀ (m : ℕ) {Q : Type*} [Group Q], Nat.card Q = p ^ m → qCentral p Q m = ⊥
  | 0, _, _, hc => eq_bot_iff.mpr fun _ _ =>
      @Subsingleton.elim _ (Nat.card_eq_one_iff_unique.mp (by simpa only [pow_zero] using hc)).1 _ 1
  | m + 1, _, _, hc => by
      obtain ⟨z, _, hz, hzp, hQc⟩ := x03 hc
      refine eq_bot_iff.mpr ((closure_le _).mpr fun _ h => ?_)
      rcases h with ⟨x, hx, rfl⟩ | ⟨a, x, hx, rfl⟩ <;> obtain ⟨j, rfl⟩ := (eq_one_iff x).mp
        (show mk' _ x ∈ (⊥ : Subgroup _) from x4c m hQc ▸
          m_qCl p _ m ⟨x, hx, rfl⟩)
      · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hzp, one_zpow]; rfl
      · change a⁻¹ * _ * a * _ = 1; rw [mul_assoc a⁻¹,
          ← mem_center_iff.mp (inv_mem (zpow_mem hz j)) a, inv_mul_cancel_left, inv_mul_cancel]
private lemma x2d {p : ℕ} [hp : Fact p.Prime] :
    ∀ {m : ℕ} {Q : Type*} [Group Q], Nat.card Q = p ^ m → ∀ {H : Subgroup Q}, H ≠ ⊤ →
      ∃ (M : Subgroup Q) (_ : M.Normal), H ≤ M ∧ Nat.card (Q ⧸ M) = p ^ 1
  | 0, _, _, hc, H, hH => (hH (top_unique fun g _ =>
      (show g ∈ (⊥ : Subgroup _) from x4c 0 hc ▸ trivial) ▸ one_mem H)).elim
  | m + 1, _, _, hc, H, hH => by
      obtain ⟨z, _, hz, hzp, hQc⟩ := x03 hc; let π := mk' (zpowers z)
      by_cases htop : H.map π = ⊤
      · have hdec (g) : ∃ h ∈ H, ∃ j : ℤ, g = h * z ^ j :=
          let ⟨h, hh, e⟩ := (htop ▸ trivial : π g ∈ H.map π)
          let ⟨j, hj⟩ := QuotientGroup.eq.mp e; ⟨h, hh, j, eq_mul_of_inv_mul_eq hj.symm⟩
        have hzH : z ∉ H := fun hzH => hH (top_unique fun g _ =>
          let ⟨h, hh, j, e⟩ := hdec g; e ▸ mul_mem hh (zpow_mem hzH j))
        have : H.Normal := ⟨fun x hx g => let ⟨h, hh, j, e⟩ := hdec g; e ▸ by
          rw [mul_assoc h, ← mem_center_iff.mp (zpow_mem hz j) x]
          simpa only [mul_inv_rev, mul_assoc,
            mul_inv_cancel_left] using mul_mem (mul_mem hh hx) (inv_mem hh)⟩
        refine ⟨H, ‹_›, le_rfl, ?_⟩
        rw [pow_one, ← card_top, ← show zpowers (mk' H z) = ⊤ from top_unique (Quotient.ind
          fun g _ => let ⟨u, hu, j, e⟩ := hdec g; ⟨j, by change mk' H z ^ j = mk' H g; rw [e,
            map_mul, show mk' H u = 1 from (eq_one_iff u).mpr hu, one_mul, map_zpow]⟩),
          Nat.card_zpowers]
        exact (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (by
          rw [← map_pow, hzp, map_one]))).resolve_left fun e =>
            hzH ((eq_one_iff z).mp (orderOf_eq_one_iff.mp e))
      · obtain ⟨K, _, hHK, hKc⟩ := x2d hQc htop; let ψ := (mk' K).comp π
        exact ⟨ψ.ker, ψ.normal_ker, fun x hx => (eq_one_iff _).mpr (hHK ⟨x, hx, rfl⟩),
          (Nat.card_congr (quotientKerEquivOfSurjective ψ
            (mk_surjective.comp mk_surjective)).toEquiv).trans hKc⟩
private lemma x24 (p : ℕ) [hp : Fact p.Prime] {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    ∀ k : ℕ, ∃ m : ℕ, Nat.card (FreeGroup (Fin n) ⧸ qCentral (p ^ s) (FreeGroup (Fin n)) k) = p ^ m
  | 0 => ⟨0, by rw [qCentral, ← index_eq_card, index_top, pow_zero]⟩
  | k + 1 => by
      let q := p ^ s; let Fk := qCentral q (FreeGroup (Fin n)) k; let ψ := mk' Fk
      obtain ⟨m0, hm0⟩ := x24 p hs n k
      have _ := Nat.finite_of_card_ne_zero (hm0 ▸ pow_ne_zero m0 hp.out.ne_zero)
      let π := mk' (qCentral q (FreeGroup (Fin n)) (k + 1)); let N := Fk.map π
      let _ : CommGroup N := { (inferInstance : Group N) with
        mul_comm := fun ⟨_, u, hu, e1⟩ ⟨_, v, _, e2⟩ =>
          Subtype.ext (e1 ▸ e2 ▸ (q39 (gC_L hu v)).eq) }
      have hexp (a : N) : a ^ q = 1 := let ⟨_, u, hu, e⟩ := a
        Subtype.ext (e ▸ (map_pow π u q).symm.trans ((eq_one_iff _).mpr (q17 hu)))
      let _ : Module (ZMod q) (Additive N) := AddCommGroup.zmodModule hexp
      let sg (t : (_ ⧸ Fk) × Fin n) := t.1.out * of t.2 * (t.1 * ψ (of t.2)).out⁻¹
      let gA t : Additive N :=
        .ofMul ⟨π (sg t), _, (eq_one_iff _).mp (by change ψ _ = 1; simp [ψ, sg]), rfl⟩
      let S := ((Submodule.span (ZMod q) (range gA)).toAddSubgroup.toSubgroup.map N.subtype).comap π
      have hsg t : sg t ∈ S :=
        ⟨(gA t).toMul, Submodule.subset_span (R := ZMod q) (M := Additive N) ⟨t, rfl⟩, rfl⟩
      have hwd w : ∀ c, c.out * w * (c * ψ w).out⁻¹ ∈ S := FreeGroup.induction_on w
        (fun _ => by simp only [mul_one, map_one, mul_inv_cancel, one_mem]) (fun i c => hsg (c, i))
        (fun i _ c => by simpa [sg, ψ, mul_assoc] using S.inv_mem (hsg (c * (ψ (of i))⁻¹, i)))
        fun a b ha hb c => by simpa [ψ, mul_assoc] using mul_mem (ha c) (hb (c * ψ a))
      have : NeZero q := ⟨pow_ne_zero s hp.out.ne_zero⟩
      have : Finite (Additive N) := (Module.finite_iff_finite (R := ZMod q)).mp
        ⟨⟨(finite_range gA).toFinset, by
          rw [Set.Finite.coe_toFinset]; refine top_unique fun a _ => ?_
          rcases a with ⟨va, w, hw, he⟩; obtain ⟨y, hy, ey⟩ := hwd w 1
          change y.1 = π _ at ey; rw [show ψ w = 1 from (eq_one_iff w).mpr hw, mul_one, map_mul,
            map_mul, map_inv, (q39 (gC_L
              ((eq_one_iff _).mp (out_eq' 1)) w)).eq, mul_inv_cancel_right] at ey
          rwa [← (Subtype.ext (ey.trans he) : y = ⟨va, w, hw, he⟩)]⟩⟩
      have : Finite N := Finite.of_equiv _ Additive.toMul
      obtain ⟨m1, hm1⟩ := IsPGroup.iff_card.mp (fun a => ⟨s, hexp a⟩ : IsPGroup p N)
      exact ⟨m1 + m0, by rw [← card_mul_index N, hm1, index_eq_card, Nat.card_congr
        (quotientQuotientEquivQuotient _ Fk (qCentral_succ_le q _ k)).toEquiv, hm0, pow_add]⟩

/-- Depth-`k` `p`-central free quotient. -/
abbrev FreePQuot (p n k : ℕ) : Type :=
  FreeGroup (Fin n) ⧸ qCentral p (FreeGroup (Fin n)) k

/-- Transition homomorphism from depth `k + 1` to depth `k` of `FreePQuot`. -/
def freePQuotStep (p n k : ℕ) : FreePQuot p n (k + 1) →* FreePQuot p n k :=
  have _ := qCentral_normal p (FreeGroup (Fin n)) (k + 1)
  have _ := qCentral_normal p (FreeGroup (Fin n)) k
  QuotientGroup.map _ _ (MonoidHom.id _)
    ((Subgroup.comap_id (qCentral p (FreeGroup (Fin n)) k)).symm ▸
      qCentral_succ_le p (FreeGroup (Fin n)) k)

instance instTopFreePQuot (p n k : ℕ) : TopologicalSpace (FreePQuot p n k) := ⊥
instance instDiscFreePQuot (p n k : ℕ) : DiscreteTopology (FreePQuot p n k) := ⟨rfl⟩

/-- Free pro-`p` group of rank `n`. -/
def FreeProP (p n : ℕ) : Type :=
  {x : ∀ k : ℕ, FreePQuot p n k // ∀ k : ℕ, freePQuotStep p n k (x (k + 1)) = x k}

instance instGroupFreeProP (p n : ℕ) : Group (FreeProP p n) where
  one := ⟨1, fun k => map_one (freePQuotStep p n k)⟩
  mul a b := ⟨a.1 * b.1, fun k => (map_mul _ _ _).trans (congrArg₂ _ (a.2 k) (b.2 k))⟩
  inv a := ⟨a.1⁻¹, fun k => (map_inv _ _).trans (congrArg _ (a.2 k))⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc ..)
  one_mul _ := Subtype.ext (one_mul ..); mul_one _ := Subtype.ext (mul_one ..)
  inv_mul_cancel _ := Subtype.ext (inv_mul_cancel ..)
instance instTopFreeProP (p n : ℕ) : TopologicalSpace (FreeProP p n) :=
  .induced Subtype.val Pi.topologicalSpace
instance instT2FreeProP (p n : ℕ) : T2Space (FreeProP p n) :=
  .of_injective_continuous Subtype.val_injective continuous_induced_dom
instance instTopGroupFreeProP (p n : ℕ) : IsTopologicalGroup (FreeProP p n) :=
  Topology.IsInducing.subtypeVal.topologicalGroup
    (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ : FreeProP p n →* ∀ k, FreePQuot p n k)
instance instCompactFreeProP (p n : ℕ) [Fact p.Prime] : CompactSpace (FreeProP p n) := by
  have : ∀ k, Finite (FreePQuot p n k) := fun k =>
    let ⟨m, hm⟩ := x24 p (s := 1) le_rfl n k
    Nat.finite_of_card_ne_zero (pow_one p ▸ hm ▸ pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  refine isCompact_iff_compactSpace.mp (IsClosed.isCompact ?_)
  change IsClosed {x : ∀ k, FreePQuot p n k | ∀ k, _ = x k}; rw [ofPred_forall]
  exact isClosed_iInter fun k => isClosed_eq
    (continuous_of_discreteTopology.comp (continuous_apply _)) (continuous_apply k)
private def fpPrj (p n k : ℕ) : FreeProP p n →* FreePQuot p n k where
  toFun x := x.1 k; map_one' := rfl; map_mul' _ _ := rfl
private lemma fpP_c (p n k : ℕ) : Continuous (fpPrj p n k) :=
  (continuous_apply k).comp continuous_induced_dom
private lemma pr_11 {p n : ℕ} {j k : ℕ} (hjk : j ≤ k) (x : FreeProP p n) :
    (have _ := qCentral_normal p (FreeGroup (Fin n)) k
     have _ := qCentral_normal p (FreeGroup (Fin n)) j
     QuotientGroup.map _ _ (MonoidHom.id _)
       (by simpa only [comap_id] using x01 hjk) (x.1 k)) = x.1 j := by
  induction k, hjk using Nat.le_induction with
  | base => exact Quotient.inductionOn' (x.1 j) fun _ => rfl
  | succ k _ ih => rw [← ih, ← x.2 k]; exact Quotient.inductionOn' (x.1 (k + 1)) fun _ => rfl

/-- Canonical homomorphism from the abstract free group into `FreeProP p n`. -/
def freeProPOf (p n : ℕ) : FreeGroup (Fin n) →* FreeProP p n where
  toFun w := ⟨fun _ => QuotientGroup.mk w, fun _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The `i`-th canonical topological generator of `FreeProP p n`. -/
def freeProPGen (p n : ℕ) (i : Fin n) : FreeProP p n :=
  freeProPOf p n (FreeGroup.of i)
private lemma w19 (p n k : ℕ) : Function.Surjective (fpPrj p n k) :=
  Quotient.ind fun w => ⟨freeProPOf p n w, rfl⟩
private lemma pr_08 {p n : ℕ} {U : Set (FreeProP p n)}
    (hU : U ∈ nhds (1 : FreeProP p n)) :
    ∃ k : ℕ, ((fpPrj p n k).ker : Set (FreeProP p n)) ⊆ U := by
  rw [nhds_induced, Filter.mem_comap] at hU; rcases hU with ⟨V, hV, hVU⟩
  rw [nhds_pi, Filter.mem_pi'] at hV; rcases hV with ⟨I, t, ht, hIV⟩
  refine ⟨I.sup id, fun x hx => hVU (hIV fun j hj => ?_)⟩
  have e := pr_11 (Finset.le_sup (f := id) hj) x
  rw [show x.1 _ = 1 from hx, map_one] at e; exact (e ▸ mem_of_mem_nhds (ht j) : x.1 j ∈ t j)
private lemma x46 (p n : ℕ) : DenseRange (freeProPOf p n) := fun x =>
  mem_closure_iff_nhds.mpr fun _ hU => by
    obtain ⟨k, hk⟩ := pr_08
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa only
        [Pi.mul_apply, id_eq, mul_one] using hU))
    obtain ⟨w, hw⟩ := mk_surjective (x.1 k)
    have he : (x.1 k)⁻¹ * QuotientGroup.mk w = 1 := hw ▸ inv_mul_cancel _
    exact ⟨_, by simpa using @hk (x⁻¹ * freeProPOf p n w) he, w, rfl⟩
private lemma pr_04 (p n : ℕ) :
    (Subgroup.closure (Set.range (freeProPGen p n))).topologicalClosure = ⊤ :=
  top_unique fun x _ => _root_.closure_mono (range_subset_iff.mpr fun w =>
    FreeGroup.induction_on w (one_mem _) (fun i => subset_closure ⟨i, rfl⟩)
      (fun i _ => (map_inv (freeProPOf p n) _).symm ▸ inv_mem (subset_closure ⟨i, rfl⟩))
      fun _ _ a b => (map_mul (freeProPOf p n) _ _).symm ▸ mul_mem a b) (x46 p n x)
private lemma x0e {G H ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {f : G →* H} (hf : Continuous f)
    (hfs : Function.Surjective f) {g : ι → G}
    (hg : (Subgroup.closure (range g)).topologicalClosure = ⊤) :
    (Subgroup.closure (range fun i => f (g i))).topologicalClosure = ⊤ :=
  let A := Subgroup.closure (range g); let B := Subgroup.closure (range fun i => f (g i))
  top_unique fun y _ => let ⟨x, hx⟩ := hfs y; hx ▸ _root_.closure_mono
    (image_subset_iff.mpr ((closure_le (comap f B)).mpr (forall_mem_range.mpr fun i =>
      (subset_closure ⟨i, rfl⟩ : _ ∈ B))) : f '' (A : Set G) ⊆ B)
    (image_closure_subset_closure_image hf (mem_image_of_mem f
      (hg.symm ▸ trivial : x ∈ A.topologicalClosure)))
private lemma x6e {G H ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [T2Space H] {g : ι → G}
    (hg : (Subgroup.closure (range g)).topologicalClosure = ⊤) {φ ψ : G →* H}
    (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ i, φ (g i) = ψ (g i)) : φ = ψ :=
  DFunLike.ext _ _ fun _ => closure_minimal
    ((closure_le (φ.eqLocus ψ)).mpr (forall_mem_range.mpr h)) (isClosed_eq hφ hψ)
    (hg.symm ▸ trivial : _ ∈ (Subgroup.closure _).topologicalClosure)
private def fpLFn {p n m : ℕ} [Fact p.Prime] {Q : Type*} [Group Q]
    (hcard : Nat.card Q = p ^ m) (f : Fin n → Q) : FreeProP p n →* Q :=
  have _ := qCentral_normal p (FreeGroup (Fin n)) m
  (QuotientGroup.lift _ (FreeGroup.lift f) fun w hw => show FreeGroup.lift f w ∈ (⊥ : Subgroup Q)
    from x4c m hcard ▸
      m_qCl p (FreeGroup.lift f) m ⟨w, hw, rfl⟩).comp (fpPrj p n m)
private lemma pr_09 {p n m : ℕ} [Fact p.Prime] {Q : Type*} [Group Q]
    (hcard : Nat.card Q = p ^ m) (f : Fin n → Q) (i : Fin n) :
    fpLFn hcard f (freeProPGen p n i) = f i := lift_apply_of
private lemma x45 (p : ℕ) (H : Type*) [Group H] (j : ℕ) :
    qCentral p (H ⧸ qCentral p H j) j = ⊥ := by
  have hs r : qCentral p (H ⧸ qCentral p H j) r ≤ (qCentral p H r).map (mk' _) := by
    induction r with | zero => exact Quotient.ind fun g _ => ⟨g, trivial, rfl⟩ | succ _ ih =>
      refine (closure_le _).mpr fun _ h => ?_
      rcases h with ⟨_, hx, rfl⟩ | ⟨a, _, hx, rfl⟩ <;> obtain ⟨g, hg, rfl⟩ := ih hx
      exacts [⟨_, q17 hg, rfl⟩,
        Quotient.inductionOn' a fun b => ⟨_, q34 b hg, rfl⟩]
  exact eq_bot_iff.mpr fun _ h => let ⟨g, hg, e⟩ := hs j h; e ▸ (eq_one_iff g).mpr hg
private def x14 {p m n : ℕ} (f : Fin m → FreeProP p n) (k : ℕ) :
    FreePQuot p m k →* FreePQuot p n k :=
  QuotientGroup.lift _ (lift fun i => (f i).1 k) fun w hw =>
    show lift (fun i => (f i).1 k) w ∈ (⊥ : Subgroup _) from
      x45 p (FreeGroup (Fin n)) k ▸ m_qCl p _ k ⟨w, hw, rfl⟩
private lemma x2e {p m n : ℕ} (f : Fin m → FreeProP p n) (k : ℕ) (q) :
    freePQuotStep p n k (x14 f (k + 1) q) = x14 f k (freePQuotStep p m k q) :=
  Quotient.inductionOn' q (DFunLike.congr_fun (ext_hom
    (f := (freePQuotStep p n k).comp (lift fun i => (f i).1 (k + 1)))
    (g := lift fun i => (f i).1 k) fun i => by simpa using (f i).2 k))
private def fpLft {p m n : ℕ} (f : Fin m → FreeProP p n) :
    FreeProP p m →* FreeProP p n where
  toFun x := ⟨fun k => x14 f k (x.1 k),
    fun k => (x2e f k (x.1 (k + 1))).trans (congrArg _ (x.2 k))⟩
  map_one' := Subtype.ext (funext fun k => map_one (x14 f k))
  map_mul' x y := Subtype.ext (funext fun k => map_mul (x14 f k) (x.1 k) (y.1 k))
private lemma fpL_c {p m n : ℕ} (f : Fin m → FreeProP p n) :
    Continuous (fpLft f) := continuous_induced_rng.mpr (continuous_pi fun k =>
  continuous_of_discreteTopology.comp (fpP_c p m k))
private lemma fpL_g {p m n : ℕ} (f : Fin m → FreeProP p n) (i : Fin m) :
    fpLft f (freeProPGen p m i) = f i :=
  Subtype.ext (funext fun k => (lift_apply_of : lift (fun j => (f j).1 k) (of i) = _))
private lemma fpExt {p n : ℕ} {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    {φ ψ : FreeProP p n →* H} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ i : Fin n, φ (freeProPGen p n i) = ψ (freeProPGen p n i)) : φ = ψ :=
  x6e (pr_04 p n) hφ hψ h
private noncomputable def x06 {p n : ℕ} [Fact p.Prime] (f : Fin n → FreeProP p n)
    (hgen : ∀ g : FreePQuot p n 1, g ∈ Subgroup.closure (Set.range fun i => (f i).1 1)) :
    FreeProP p n ≃ₜ* FreeProP p n :=
  have hbij : Function.Bijective (fpLft f) := by
    have hbk k : Function.Bijective (x14 f k) := by
      obtain ⟨m, hm⟩ := x24 p (s := 1) le_rfl n k; rw [pow_one] at hm
      have _ := Nat.finite_of_card_ne_zero (hm ▸ pow_ne_zero m (Fact.out : p.Prime).ne_zero)
      refine (fun h => ⟨Finite.injective_iff_surjective.mpr h, h⟩) (MonoidHom.range_eq_top.mp ?_)
      rcases k with _ | k
      · exact top_unique (Quotient.ind fun w _ => ⟨1, ((eq_one_iff w).mpr (mem_top w)).symm⟩)
      by_contra hne; obtain ⟨M, _, hHM, h1⟩ := x2d hm hne
      let ψ : FreePQuot p n 1 →* _ ⧸ M := QuotientGroup.lift _ ((mk' M).comp (mk' _)) fun w hw =>
        show _ ∈ (⊥ : Subgroup _) from x4c 1 h1 ▸
          m_qCl p ((mk' M).comp (mk' _)) 1 ⟨w, hw, rfl⟩
      have : Unique (_ ⧸ M) := ⟨⟨1⟩, Quotient.ind (Quotient.ind fun w => (closure_le ψ.ker).mpr
        (forall_mem_range.mpr fun i => by
          obtain ⟨u, hu⟩ := mk_surjective ((f i).1 (k + 1))
          rw [← pr_11 k.succ_pos (f i), ← hu]
          exact (eq_one_iff _).mpr (hHM ⟨QuotientGroup.mk (of i),
            (lift_apply_of : lift (fun j => (f j).1 _) (of i) = _).trans hu.symm⟩))
        (hgen (QuotientGroup.mk w)))⟩
      exact (Fact.out : p.Prime).ne_one (by simpa using h1.symm)
    refine ⟨fun _ _ h => Subtype.ext (funext fun k => (hbk k).1 (congrArg (fun z => z.1 k) h)),
      fun y => ⟨⟨fun k => Function.surjInv (hbk k).2 (y.1 k), fun k => (hbk k).1 (by
        rw [← x2e, Function.surjInv_eq (hbk _).2, Function.surjInv_eq (hbk k).2, y.2 k])⟩,
        Subtype.ext (funext fun k => Function.surjInv_eq (hbk k).2 _)⟩⟩
  { toMulEquiv := MulEquiv.ofBijective (fpLft f) hbij
    continuous_toFun := fpL_c f
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ hbij) (fpL_c f)).continuous_invFun }

/-- The canonical Demushkin relator word of invariant `q` in `2 * g` generators. -/
def demushkinWord (q g : ℕ) : FreeGroup (Fin (2 * g)) :=
  (if h : 0 < 2 * g then (FreeGroup.of ⟨0, h⟩) ^ q else 1) *
    commPairProd g (fun i => if h : i < 2 * g then FreeGroup.of ⟨i, h⟩ else 1)
private lemma w15 {G H : Type*} [Group G] [Group H] (φ : G →* H) (u : ℕ → G) :
    ∀ m, φ (commPairProd m u) = commPairProd m (φ ∘ u)
  | 0 => map_one φ
  | m + 1 => by
      simp only [commPairProd, groupComm, map_mul, w15 φ u m, map_inv, Function.comp_apply]
private lemma x6f {G : Type*} [CommGroup G] (m : ℕ) (f : ℕ → G) : commPairProd m f = 1 := by
  induction m with | zero => rfl | succ _ ih => simp only [commPairProd, ih, groupComm, mul_comm,
      mul_inv_cancel_left, mul_inv_cancel, mul_one]
private lemma mDW_r {H : Type*} [Group H] (q : ℕ) {g : ℕ} (hg : 1 ≤ g)
    (φ : FreeGroup (Fin (2 * g)) →* H) :
    let d := 2 * g - 2
    have hd : d + 2 = 2 * g := by omega
    φ (demushkinWord q g) = demushkinRelator q d (fun i => φ (FreeGroup.of (i.cast hd))) := by
  intro d hd; rw [demushkinWord, demushkinRelator, dif_pos (by omega), map_mul, map_pow, w15,
    show d / 2 + 1 = g by omega]; congr 2; ext k; simp only [Function.comp_apply, hd]
  split_ifs <;> simp [map_one]

/-- Closed normal subgroup of `FreeProP p (2 * g)` generated by `demushkinWord q g`. -/
def demushkinRelSub (p q g : ℕ) : Subgroup (FreeProP p (2 * g)) :=
  (Subgroup.normalClosure ({freeProPOf p (2 * g) (demushkinWord q g)} : Set _)).topologicalClosure

instance instNormalDemushkinRelSub (p q g : ℕ) : (demushkinRelSub p q g).Normal :=
  is_normal_topologicalClosure _

/-- Pro-`p` Demushkin group of invariant `q`. -/
def DemushkinGroup (p q g : ℕ) : Type :=
  FreeProP p (2 * g) ⧸ demushkinRelSub p q g

instance instGroupDemushkin (p q g : ℕ) : Group (DemushkinGroup p q g) :=
  QuotientGroup.Quotient.group _
instance instTopDemushkin (p q g : ℕ) : TopologicalSpace (DemushkinGroup p q g) :=
  QuotientGroup.instTopologicalSpace _
instance instTopGroupDemushkin (p q g : ℕ) : IsTopologicalGroup (DemushkinGroup p q g) :=
  QuotientGroup.instIsTopologicalGroup (demushkinRelSub p q g)
instance instT2Demushkin (p q g : ℕ) : T2Space (DemushkinGroup p q g) :=
  have : IsClosed (demushkinRelSub p q g : Set (FreeProP p (2 * g))) :=
    isClosed_topologicalClosure _
  inferInstanceAs (T2Space (FreeProP p (2 * g) ⧸ demushkinRelSub p q g))
instance instCompactDemushkin (p q g : ℕ) [Fact p.Prime] : CompactSpace (DemushkinGroup p q g) :=
  Quotient.compactSpace

/-- Quotient homomorphism from `FreeProP p (2 * g)` onto `DemushkinGroup p q g`. -/
def demushkinMk (p q g : ℕ) : FreeProP p (2 * g) →* DemushkinGroup p q g :=
  QuotientGroup.mk' (demushkinRelSub p q g)

/-- The `i`-th canonical topological generator of `DemushkinGroup p q g`. -/
def demushkinGen (p q g : ℕ) (i : Fin (2 * g)) : DemushkinGroup p q g :=
  demushkinMk p q g (freeProPGen p (2 * g) i)
private lemma dMk_c (p q g : ℕ) : Continuous (demushkinMk p q g) := continuous_quot_mk
private lemma dMk_s (p q g : ℕ) : Function.Surjective (demushkinMk p q g) :=
  QuotientGroup.mk_surjective
private lemma dG_tC (p q g : ℕ) :
    (Subgroup.closure (Set.range (demushkinGen p q g))).topologicalClosure = ⊤ :=
  x0e (dMk_c p q g) (dMk_s p q g) (pr_04 p (2 * g))
private lemma dG_rl (p q : ℕ) {g : ℕ} (hg : 1 ≤ g) :
    demushkinRelator q (2 * g - 2)
      (fun i => demushkinGen p q g (i.cast (by omega))) = 1 :=
  (mDW_r q hg ((demushkinMk p q g).comp (freeProPOf p (2 * g)))).symm.trans
    ((eq_one_iff _).mpr (_root_.subset_closure (subset_normalClosure rfl)))
private noncomputable def pr_02 {p q g : ℕ} {H : Type*} [Group H] [TopologicalSpace H]
    [T2Space H] (φ : FreeProP p (2 * g) →* H) (hφ : Continuous φ)
    (hrel : φ (freeProPOf p (2 * g) (demushkinWord q g)) = 1) : DemushkinGroup p q g →* H :=
  QuotientGroup.lift (demushkinRelSub p q g) φ fun _ hx =>
    closure_minimal (normalClosure_le_normal (singleton_subset_iff.mpr hrel))
      (isClosed_singleton.preimage hφ) hx
private lemma pr_19 {p q g : ℕ} {H : Type*} [Group H] [TopologicalSpace H] [T2Space H]
    (φ : FreeProP p (2 * g) →* H) (hφ : Continuous φ)
    (hrel : φ (freeProPOf p (2 * g) (demushkinWord q g)) = 1) :
    Continuous (pr_02 φ hφ hrel) := hφ.quotient_lift _
private lemma pr_13 {p n r : ℕ} [Fact p.Prime] {Q : Type*} [Group Q]
    [TopologicalSpace Q] [DiscreteTopology Q] (hQ : Nat.card Q = p ^ r) (f : Fin n → Q) :
    Continuous (fpLFn hQ f) :=
  (continuous_of_discreteTopology (α := FreePQuot p n r)).comp (fpP_c p n r)
private def x28 (p m : ℕ) : Type := ZMod (p ^ (m + 1)) ×
  (Units.map (ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (ZMod p)).toMonoidHom).ker
private instance s4_instGroupFoxFin (p m : ℕ) : Group (x28 p m) where
  one := (0, 1); mul x y := (x.1 + x.2.1.1 * y.1, x.2 * y.2); inv x := (-(x.2⁻¹).1.1 * x.1, x.2⁻¹)
  mul_assoc _ _ _ := Prod.ext (by change _ + _ + _ * _ * _ = _ + _ * (_ + _); ring) (mul_assoc ..)
  one_mul x := Prod.ext (by change 0 + 1 * x.1 = x.1; ring) (one_mul ..)
  mul_one x := Prod.ext (by change x.1 + _ * 0 = x.1; ring) (mul_one ..)
  inv_mul_cancel x := Prod.ext (by change -_ * x.1 + _ * x.1 = 0; ring) (inv_mul_cancel ..)
private lemma x62 (p m : ℕ) [hp : Fact p.Prime] :
    Nat.card (x28 p m) = p ^ (2 * m + 1) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩; have hc := card_mul_index
    (Units.map (ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (ZMod p)).toMonoidHom).ker
  rw [index_ker, MonoidHom.range_eq_top.mpr fun u => ⟨ZMod.unitOfCoprime u.1.val
    ((ZMod.val_coe_unit_coprime u).pow_right _), Units.ext (by simp [ZMod.coe_unitOfCoprime])⟩,
    card_top] at hc; simp_rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hc
  rw [Nat.totient_prime_pow_succ hp.out, Nat.totient_prime hp.out] at hc
  rw [x28, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.eq_of_mul_eq_mul_right
    (Nat.sub_pos_of_lt hp.out.one_lt) hc, ← pow_add, add_right_comm, ← two_mul]
private noncomputable def x09 {p q : ℕ} [Fact p.Prime] [Fact (p ∣ q)] :
    OnePlusQ p q →* ℤ_[p] := ⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩
private noncomputable def xa5 (p q m : ℕ) [Fact p.Prime] [hq : Fact (p ∣ q)] :
    ZpSemidirect p q →* x28 p m :=
  let π := PadicInt.toZModPow (p := p) (m + 1)
  ⟨⟨fun x => (π x.1, ⟨Units.map π.toMonoidHom (x09.toHomUnits x.2), Units.ext (by
      obtain ⟨_, rfl⟩ := hq.out; obtain ⟨_, hz⟩ := x.2.2
      change ZMod.castHom _ (ZMod p) (π x.2.1) = 1; rw [eq_add_of_sub_eq hz]; simp)⟩),
    Prod.ext (map_zero π) (Subtype.ext (Units.ext (map_one π)))⟩, fun x y =>
      Prod.ext (by change π (x.1 + x.2.1 * y.1) = π x.1 + π x.2.1 * π y.1; simp only [map_add,
        map_mul])
        (Subtype.ext (Units.ext (map_mul π ..)))⟩
private lemma x2c {p q n : ℕ} [hp : Fact p.Prime] [Fact (p ∣ q)]
    (a : Fin n → ℤ_[p]) (u : Fin n → OnePlusQ p q) :
    ∃ Φ : FreeProP p n →* ZpSemidirect p q, Continuous Φ ∧
      ∀ j : Fin n, Φ (freeProPGen p n j) = (a j, u j) := by
  let π := xa5 p q; let pr (k : ℕ) : ℝ := (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  let g j : ZpSemidirect p q := (a j, u j)
  let L m := fpLFn (x62 p m) (π m ∘ g)
  have hL {m} {y z : FreeProP p n} (h : y.1 (2 * m + 1) = z.1 (2 * m + 1)) : L m y = L m z := by
    dsimp only [L, fpLFn, MonoidHom.comp_apply, fpPrj, MonoidHom.coe_mk,
      OneHom.coe_mk]; rw [h]
  have hπ {m x y} : π m x = π m y ↔ dist x y ≤ pr m := by
    have hz {s t : ℤ_[p]} :
        PadicInt.toZModPow (m + 1) s = PadicInt.toZModPow (m + 1) t ↔ dist s t ≤ pr m := by
      rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
        RingHom.mem_ker, map_sub, sub_eq_zero]
    exact ⟨fun h => max_le (hz.mp (congrArg Prod.fst h)) (hz.mp (congrArg (fun z => z.2.1.1) h)),
      fun h => Prod.ext (hz.mpr ((le_max_left ..).trans h))
        (Subtype.ext (Units.ext (hz.mpr ((le_max_right ..).trans h))))⟩
  have hlt {ε} (hε : 0 < ε) : ∃ m, pr m < ε :=
    let ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
    ⟨m, (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega)).trans_lt hm⟩
  have inj {x y} (h : ∀ m, π m x = π m y) : x = y :=
    eq_of_forall_dist_le fun _ hε => let ⟨m, hm⟩ := hlt hε; (hπ.mp (h m)).trans hm.le
  have hex x : ∃ z, ∀ m, π m z = L m x := by
    obtain ⟨z, _, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq fun m =>
      mem_univ (lift g (x.1 (2 * m + 1)).out)
    refine ⟨z, fun m => ?_⟩
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht _ (zpow_pos (Nat.cast_pos.mpr hp.out.pos) _)
    let r := 2 * φ (max k m) + 1; have _ := (le_max_right k m).trans (hφ.id_le (max k m))
    have hwk : x.1 (2 * m + 1) = QuotientGroup.mk (x.1 r).out :=
      (pr_11 (show 2 * m + 1 ≤ r by omega) x).symm.trans
        (congrArg (QuotientGroup.map _ _ _ _) (out_eq' (x.1 r)).symm)
    refine (hπ.mpr (hk _ (le_max_left k m)).le).symm.trans ?_
    rw [hL (z := freeProPOf p n (x.1 r).out) hwk]
    exact DFunLike.congr_fun (ext_hom (f := (π m).comp (lift g)) (g := lift (π m ∘ g))
      fun _ => by simp only [MonoidHom.coe_comp, Function.comp_apply, lift_apply_of]) _
  choose Φ hf using hex
  exact ⟨⟨⟨Φ, inj fun m => by simp [hf]⟩, fun _ _ => inj fun m => by simp [hf]⟩,
    continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun _ hε =>
      let ⟨m, hm⟩ := hlt hε; Filter.mem_of_superset (((isOpen_discrete {x.1 _}).preimage
        (fpP_c p n (2 * m + 1))).mem_nhds rfl) fun y hy => (hπ.mp
          ((hf y m).trans ((hL hy).trans (hf x m).symm))).trans_lt hm,
    fun j => inj fun m => (hf _ m).trans (pr_09 _ _ j)⟩
private noncomputable def x57 {p q n : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    {χ : FreeProP p n →* OnePlusQ p q} {D : FreeProP p n → ℤ_[p]} (h1 : D 1 = 0)
    (hm : ∀ x y, D (x * y) = D x + (χ x).1 * D y) : FreeProP p n →* ZpSemidirect p q :=
  ⟨⟨fun x => (D x, χ x), Prod.ext h1 (map_one χ)⟩, fun x y => Prod.ext (hm x y) (map_mul χ x y)⟩
private noncomputable def x6c {p q : ℕ} [Fact p.Prime] [Fact (p ∣ q)] :
    ZpSemidirect p q →* OnePlusQ p q := ⟨⟨Prod.snd, rfl⟩, fun _ _ => rfl⟩
private lemma q01E {p q n : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    (χ : FreeProP p n →* OnePlusQ p q) (i : Fin n) :
    ∃ D : FreeProP p n → ℤ_[p], Continuous χ → Continuous D ∧ D 1 = 0 ∧
      (∀ j : Fin n, D (freeProPGen p n j) = if j = i then 1 else 0) ∧
      ∀ x y : FreeProP p n, D (x * y) = D x + (χ x).1 * D y := by
  let ex := x2c (fun j => if j = i then 1 else 0) (χ ∘ freeProPGen p n)
  let Φ := Classical.choose ex; obtain ⟨hc, hg⟩ := Classical.choose_spec ex
  refine ⟨fun x => (Φ x).1, fun hχ => ?_⟩
  have hs := DFunLike.congr_fun (fpExt (φ := x6c.comp Φ)
    (continuous_snd.comp hc) hχ fun j => congrArg Prod.snd (hg j))
  exact ⟨continuous_fst.comp hc, congrArg Prod.fst (map_one Φ), fun j => congrArg Prod.fst (hg j),
    fun x y => (congrArg Prod.fst (map_mul Φ x y)).trans
      (by change _ + (Φ x).2.1 * _ = _; rw [show (Φ x).2 = χ x from hs x])⟩
private noncomputable def q01 {p q n : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    (χ : FreeProP p n →* OnePlusQ p q) (i : Fin n) : FreeProP p n → ℤ_[p] := (q01E χ i).choose
private lemma fD_pr {p q n : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    (χ : FreeProP p n →* OnePlusQ p q) (hχ : Continuous χ) (i : Fin n) :
    Continuous (q01 χ i) ∧ q01 χ i 1 = 0 ∧
      (∀ j : Fin n, q01 χ i (freeProPGen p n j) = if j = i then 1 else 0) ∧
      ∀ x y : FreeProP p n, q01 χ i (x * y) = q01 χ i x + (χ x).1 * q01 χ i y :=
  (q01E χ i).choose_spec hχ
private lemma q2f {p q n : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    {χ : FreeProP p n →* OnePlusQ p q} (hχ : Continuous χ) (i : Fin n) (x : FreeProP p n) :
    q01 χ i x⁻¹ = -((χ x)⁻¹).1 * q01 χ i x := by
  obtain ⟨_, h1, _, hm⟩ := fD_pr χ hχ i
  linear_combination (by simpa only [inv_mul_cancel, h1, map_inv] using (hm x⁻¹ x).symm :
    q01 χ i x⁻¹ + ((χ x)⁻¹).1 * q01 χ i x = 0)
private lemma q1b {p q n : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    {χ : FreeProP p n →* OnePlusQ p q} (hχ : Continuous χ) (i : Fin n) (x : FreeProP p n) :
    ∀ k : ℕ, q01 χ i (x ^ k) = (∑ t ∈ Finset.range k, (χ x).1 ^ t) * q01 χ i x
  | 0 => by simp only [pow_zero, (fD_pr χ hχ i).2.1, Finset.range_zero, Finset.sum_empty, zero_mul]
  | k + 1 => by
    rw [pow_succ, (fD_pr χ hχ i).2.2.2, q1b hχ i x k, Finset.sum_range_succ,
      map_pow, show (χ x ^ k).1 = (χ x).1 ^ k from map_pow x09 (χ x) k]; ring
private lemma x30 {p q n : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    {χ : FreeProP p n →* OnePlusQ p q} (hχ : Continuous χ) (i : Fin n) (a b : FreeProP p n) :
    q01 χ i (groupComm a b) = ((χ a)⁻¹).1 * (((χ b)⁻¹).1 - 1) * q01 χ i a +
      ((χ b)⁻¹).1 * (1 - ((χ a)⁻¹).1) * q01 χ i b := by
  simp only [groupComm, (fD_pr χ hχ i).2.2.2, q2f hχ, map_mul, map_inv,
    show ∀ u v : OnePlusQ p q, (u * v).1 = u.1 * v.1 from fun _ _ => rfl]
  have h1 : ((χ a)⁻¹).1 * (χ a).1 = 1 := congrArg Subtype.val (inv_mul_cancel (χ a))
  linear_combination ((χ b)⁻¹).1 * q01 χ i b * h1
private lemma q26 {p q m n : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    {χ : FreeProP p n →* OnePlusQ p q} (hχ : Continuous χ)
    {φ : FreeProP p m →* FreeProP p n} (hφ : Continuous φ) (i : Fin n) (w : FreeProP p m) :
    q01 χ i (φ w) =
      ∑ j : Fin m, q01 (χ.comp φ) j w * q01 χ i (φ (freeProPGen p m j)) := by
  obtain ⟨hc, h1, _, hm⟩ := fD_pr χ hχ i
  let χ' := χ.comp φ; have hχ' := hχ.comp hφ; have hP (j) := fD_pr χ' hχ' j
  exact congrArg Prod.fst (DFunLike.congr_fun (fpExt (φ := (x57 h1 hm).comp φ)
    (ψ := x57 (χ := χ') (D := fun y => ∑ j, q01 χ' j y *
      q01 χ i (φ (freeProPGen p m j))) (by
          simp only [(hP _).2.1, zero_mul, Finset.sum_const_zero]) fun _ _ => by
        simp_rw [(hP _).2.2.2, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum])
    ((hc.prodMk hχ).comp hφ) ((continuous_finsetSum _ fun j _ =>
      (hP j).1.mul continuous_const).prodMk hχ') fun k => Prod.ext (by
        change q01 χ i _ = ∑ j, q01 χ' j (freeProPGen ..) * _
        simp_rw [(hP _).2.2.1]; simp) rfl) w)
private lemma x12 {p q n : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    {χ : FreeProP p n →* OnePlusQ p q} (hχ : Continuous χ) (i : Fin n) :
    ∀ (k : ℕ) {w : FreeGroup (Fin n)}, w ∈ qCentral q (FreeGroup (Fin n)) k →
      (q : ℤ_[p]) ^ k ∣ q01 χ i (freeProPOf p n w) := by
  let f := freeProPOf p n; let ψ := x09.comp (χ.comp f); let d : ℤ_[p] := q
  have hs (u : OnePlusQ p q) : d ∣ ∑ t ∈ Finset.range q, u.1 ^ t :=
    (show (∑ t ∈ Finset.range q, u.1 ^ t) = d + ∑ t ∈ Finset.range q, (u.1 ^ t - 1) by
      rw [Finset.sum_sub_distrib]; simp [d]) ▸ dvd_add dvd_rfl (Finset.dvd_sum fun t _ =>
        geom_sum_mul u.1 t ▸ dvd_mul_of_dvd_right u.2 _)
  have hχk r : ∀ {u}, u ∈ qCentral q _ r → d ^ (r + 1) ∣ ψ u - 1 := by
    induction r with | zero => exact fun _ => (pow_one d).symm ▸ (χ (f _)).2 | succ _ ih =>
      refine closure_induction (fun _ h => ?_) (by rw [map_one, sub_self]; exact dvd_zero _)
        (fun a b _ _ ha hb => (by rw [map_mul]; ring : ψ (a * b) - 1 = (ψ a - 1) * ψ b + (ψ b - 1))
          ▸ dvd_add (dvd_mul_of_dvd_left ha _) hb) fun a _ ha => (by
            rw [mul_sub, neg_mul, ← map_mul, inv_mul_cancel, map_one]; ring :
              ψ a⁻¹ - 1 = -ψ a⁻¹ * (ψ a - 1)) ▸ dvd_mul_of_dvd_right ha _
      rcases h with ⟨_, hy, rfl⟩ | ⟨_, _, _, rfl⟩
      exacts [by rw [map_pow, ← geom_sum_mul, pow_succ']; exact mul_dvd_mul (hs _) (ih hy),
        by simp [ψ, groupComm, mul_comm]]
  intro k; induction k with | zero => exact fun _ => one_dvd _ | succ k ih =>
    obtain ⟨_, h0, _, hm⟩ := fD_pr χ hχ i
    refine closure_induction (by
      rintro _ (⟨_, hx, rfl⟩ | ⟨a, x, hx, rfl⟩)
      · rw [map_pow, q1b hχ, pow_succ']; exact mul_dvd_mul (hs _) (ih hx)
      · rw [show f _ = groupComm (f a) (f x) by
          simp only [groupComm, map_mul, map_inv, f], x30 hχ, pow_succ']
        have h1 : d * d ^ k ∣ ((χ (f x))⁻¹).1 - 1 := by
          rw [← pow_succ', ← map_inv χ, ← map_inv f]; exact hχk k (inv_mem hx)
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
          (mul_dvd_mul (dvd_mul_of_dvd_right (neg_sub ((χ (f a))⁻¹).1 1 ▸
            ((χ (f a))⁻¹).2.neg_right) _) (ih hx))) (by simp only [map_one, h0, dvd_zero])
      (fun _ _ _ _ ha hb => by rw [map_mul, hm]; exact dvd_add ha (dvd_mul_of_dvd_right hb _))
      fun _ _ ha => by rw [map_inv, q2f hχ]; exact dvd_mul_of_dvd_right ha _

/-- Canonical dualizing unit `(1 - q)⁻¹` in `OnePlusQ p q`. -/
noncomputable def dualizingUnit (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] : OnePlusQ p q :=
  (⟨1 - (q : ℤ_[p]), (sub_sub_cancel_left 1 (q : ℤ_[p])).symm ▸ (dvd_refl _).neg_right⟩ :
    OnePlusQ p q)⁻¹
private lemma pr_20 (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    ((dualizingUnit p q)⁻¹).1 = 1 - (q : ℤ_[p]) :=
  congrArg (·.1) (@inv_inv (OnePlusQ p q) _ ⟨1 - (q : ℤ_[p]), by
    simp only [sub_sub_cancel_left,
      dvd_neg, dvd_refl]⟩)
private lemma x27 {p q g : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    (hg : 1 ≤ g) {χ : FreeProP p (2 * g) →* OnePlusQ p q} (hχ : Continuous χ) :
    (∀ i : Fin (2 * g), q01 χ i (freeProPOf p (2 * g) (demushkinWord q g)) = 0) ↔
      (∀ j : Fin (2 * g),
        χ (freeProPGen p (2 * g) j) = if j.1 = 1 then dualizingUnit p q else 1) := by
  let of := freeProPOf p (2 * g); let gn := freeProPGen p (2 * g); let s0 : Fin g := ⟨0, hg⟩
  let ev (s : Fin g) : Fin (2 * g) := ⟨2 * s, by omega⟩
  let od (s : Fin g) : Fin (2 * g) := ⟨2 * s + 1, by omega⟩
  let c0 := (χ (gn (ev s0))).1; let iv (j) := ((χ (gn j))⁻¹).1
  let fn k : FreeGroup (Fin (2 * g)) := if h : k < 2 * g then .of ⟨k, h⟩ else 1
  have hdw i : q01 χ i (of (demushkinWord q g)) =
      (if i.1 = 0 then ∑ t ∈ Finset.range q, c0 ^ t else 0) + c0 ^ q *
        ∑ k, (iv (ev k) * (iv (od k) - 1) * (if ev k = i then 1 else 0) +
          iv (od k) * (1 - iv (ev k)) * (if od k = i then 1 else 0)) := by
    obtain ⟨_, h0, hgen, hm⟩ := fD_pr χ hχ i
    have hcp (m) (h : m ≤ g) : q01 χ i (of (commPairProd m fn)) =
        ∑ k : Fin m, q01 χ i (groupComm (gn (ev ⟨k, by omega⟩)) (gn (od ⟨k, by omega⟩))) := by
      induction m with | zero => simp only [commPairProd, map_one, h0, Finset.univ_eq_empty,
          Finset.sum_empty] | succ m ih =>
        rw [commPairProd, map_mul, hm, ih (by omega), show (χ _).1 = 1 from
          congrArg Subtype.val ((w15 (χ.comp of) fn m).trans (x6f m _)), one_mul,
          Fin.sum_univ_castSucc]; refine congrArg (_ + q01 χ i ·) ?_
        simp only [fn, dif_pos (by omega : 2 * m < 2 * g), dif_pos (by omega : 2 * m + 1 < 2 * g),
          groupComm, map_mul, map_inv]; rfl
    have h0g : of (.of ⟨0, by omega⟩) = gn (ev s0) := rfl
    rw [demushkinWord, dif_pos (by omega), map_mul, hm, map_pow, h0g, q1b hχ, hgen,
      map_pow, show (χ _ ^ q).1 = c0 ^ q from map_pow x09 _ q, hcp g le_rfl]
    simp_rw [x30 hχ, show ∀ j, q01 χ i (gn j) = if j = i then 1 else 0 from hgen]
    congr 1; simp only [Fin.ext_iff, ev, s0, Nat.mul_zero, eq_comm (a := 0)]
    split_ifs; exacts [mul_one _, mul_zero _]
  have hee k s : (ev k = ev s) = (k = s) := propext (by
      simp only [Fin.ext_iff, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false, ev])
  have hoo k s : (od k = od s) = (k = s) := propext (by simp [od, Fin.ext_iff])
  have heo k s : ev k ≠ od s := by simp only [ne_eq, Fin.ext_iff, ev, od]; omega
  have hev s : q01 χ (ev s) (of (demushkinWord q g)) =
      (if s.1 = 0 then ∑ t ∈ Finset.range q, c0 ^ t else 0) +
        c0 ^ q * (iv (ev s) * (iv (od s) - 1)) := by
    simp only [hdw, hee, fun k => eq_false (heo s k).symm, if_false, mul_zero, add_zero, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]; simp only [mul_eq_zero,
          OfNat.ofNat_ne_zero, false_or, ev]
  have hod s : q01 χ (od s) (of (demushkinWord q g)) =
      c0 ^ q * (iv (od s) * (1 - iv (ev s))) := by
    simp only [hdw, hoo, fun k => eq_false (heo k s), if_false, mul_zero, zero_add, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]; simp [od]
  have hi1 : ((1 : OnePlusQ p q)⁻¹).1 = 1 := congrArg Subtype.val (inv_one (G := OnePlusQ p q))
  have hiv j : χ (gn j) = (if j.1 = 1 then dualizingUnit p q else 1) ↔
      iv j = if j.1 = 1 then 1 - (q : ℤ_[p]) else 1 :=
    ⟨fun h => by dsimp only [iv]; rw [h]; split_ifs; exacts [pr_20 .., hi1],
      fun h => inv_injective (Subtype.ext (h.trans (by
        split_ifs; exacts [(pr_20 ..).symm, hi1.symm])))⟩
  have hP {P : Fin (2 * g) → Prop} : (∀ i, P i) ↔ ∀ s, P (ev s) ∧ P (od s) :=
    ⟨fun h _ => ⟨h _, h _⟩, fun h i => by
      let s : Fin g := ⟨i.1 / 2, by omega⟩
      exact if _ : i.1 % 2 = 0 then (Fin.ext (by dsimp [ev, s]; omega) : ev s = i) ▸ (h s).1
      else (Fin.ext (by dsimp [od, s]; omega) : od s = i) ▸ (h s).2⟩
  simp_rw [show ∀ j, freeProPGen p (2 * g) j = gn j from fun _ => rfl, hiv, hP]
  have hnz (u : OnePlusQ p q) : u.1 ≠ 0 := (x09.toHomUnits u).ne_zero
  refine ⟨fun hall => ?_, fun h s => ?_⟩
  · have ha (s) : iv (ev s) = 1 := by
      have ho := (hod s).symm.trans (hall s).2; rw [mul_eq_zero, mul_eq_zero] at ho
      exact (sub_eq_zero.mp ((ho.resolve_left (pow_ne_zero q (hnz _))).resolve_left (hnz _))).symm
    have hc0 : c0 = 1 := congrArg Subtype.val ((hiv _).mpr (by
      simpa only [mul_zero, zero_ne_one,
        ↓reduceIte, ev, s0] using ha s0))
    refine fun s => ⟨by rw [ha s, if_neg (by dsimp [ev]; omega)], ?_⟩
    have he := (hev s).symm.trans (hall s).1
    simp only [ha s, hc0, one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, od,
      propext (by omega : 2 * s.1 + 1 = 1 ↔ s.1 = 0)] at he ⊢
    split_ifs at he ⊢ <;> linear_combination he
  · have hc0 : c0 = 1 := congrArg Subtype.val ((hiv _).mpr (h s0).1)
    have h1 : iv (ev s) = 1 := by
      simpa only [ev, mul_eq_one, OfNat.ofNat_ne_one, false_and, ↓reduceIte] using (h s).1
    refine ⟨?_, by rw [hod, h1, sub_self, mul_zero, mul_zero]⟩
    rw [hev, h1, (h s).2, hc0]; simp only [one_pow, one_mul, od,
      propext (by omega : 2 * s.1 + 1 = 1 ↔ s.1 = 0)]; split_ifs <;> simp

private lemma dualizingChar_exists (p q g : ℕ) [hp : Fact p.Prime] [hq : Fact (p ∣ q)] :
    ∃ χ : DemushkinGroup p q g →* OnePlusQ p q, Continuous χ ∧
      ∀ j : Fin (2 * g), χ (demushkinGen p q g j) =
        if j.1 = 1 then dualizingUnit p q else 1 := by
  obtain ⟨Φ, hc, hg⟩ := x2c 0 fun j => if j.1 = 1 then dualizingUnit p q else 1
  let χ0 := x6c.comp Φ
  have hrel : χ0 (freeProPOf p (2 * g) (demushkinWord q g)) = 1 := by
    rw [demushkinWord, ← MonoidHom.comp_apply, map_mul, w15, x6f, mul_one]
    split_ifs; exacts [by rw [map_pow]; change (Φ (freeProPGen ..)).2 ^ q = 1
                          rw [congrArg Prod.snd (hg _), if_neg (by simp), one_pow], map_one _]
  exact ⟨pr_02 χ0 (continuous_snd.comp hc) hrel,
    (continuous_snd.comp hc).quotient_lift _, fun j => congrArg Prod.snd (hg j)⟩

/-- Canonical dualizing character. -/
noncomputable def dualizingChar (p q g : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    DemushkinGroup p q g →* OnePlusQ p q := @dite _ (∃ χ : DemushkinGroup p q g →* OnePlusQ p q,
      Continuous χ ∧ ∀ j, χ (demushkinGen p q g j) = if j.1 = 1 then dualizingUnit p q else 1)
      (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 1)
private lemma dCh_c (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] (g : ℕ) : Continuous (dualizingChar p q
  g) := by let h := dualizingChar_exists p q g; rw [dualizingChar, dif_pos h]; exact h.choose_spec.1
private lemma dCh_g (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] (g : ℕ) (j : Fin (2 * g)) :
    dualizingChar p q g (demushkinGen p q g j) = if j.1 = 1 then dualizingUnit p q else 1 := by
  have h := dualizingChar_exists p q g; rw [dualizingChar, dif_pos h]; exact h.choose_spec.2 j

/-- Basis uniqueness and invariance of `dualizingChar`. -/
theorem dualizingChar_unique (p q : ℕ) [hp : Fact p.Prime] [hq : Fact (p ∣ q)]
    {g : ℕ} (hg : 1 ≤ g) :
    (∀ z : Fin (2 * g) → DemushkinGroup p q g,
      (Subgroup.closure (Set.range z)).topologicalClosure = ⊤ →
      demushkinRelator q (2 * g - 2)
        (fun i => z (i.cast (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hg)))) = 1 →
      ∀ j : Fin (2 * g), dualizingChar p q g (z j) = if j.1 = 1 then dualizingUnit p q else 1) ∧
    (∀ (α : DemushkinGroup p q g ≃ₜ* DemushkinGroup p q g),
      (dualizingChar p q g).comp α.toMulEquiv.toMonoidHom = dualizingChar p q g) := by
  let dc := dualizingChar p q g; let mk := demushkinMk p q g
  let of := freeProPOf p (2 * g); let gn := freeProPGen p (2 * g)
  have hdc := dCh_c p q g; have hdg := dG_tC p q g
  refine (fun h f => ⟨h, f h⟩) (fun z hzg hzr => ?_)
    fun h1 (α : DemushkinGroup p q g ≃ₜ* DemushkinGroup p q g) =>
      x6e (φ := dc.comp α.toMulEquiv.toMonoidHom) hdg (hdc.comp α.continuous) hdc fun j =>
        (h1 _ (x0e α.continuous α.surjective hdg) (by
          have hr := (congrArg α.toMulEquiv.toMonoidHom (dG_rl p q hg)).trans
            (map_one α)
          rw [demushkinRelator, map_mul, map_pow, w15] at hr; refine Eq.trans ?_ hr
          refine congrArg (_ * commPairProd _ ·) (funext fun _ => ?_)
          dsimp only [Function.comp_apply]; split_ifs; exacts [rfl, (map_one α).symm]) j).trans
        (dCh_g p q g j).symm
  let R := of (demushkinWord q g); let χ₀ := dc.comp mk; have hχ₀ := hdc.comp (dMk_c ..)
  have hDR := (x27 (χ := χ₀) hg hχ₀).mpr (dCh_g p q g)
  have hDk (i x) (hx : x ∈ demushkinRelSub p q g) : q01 χ₀ i x = 0 :=
    let ⟨hc, h0, _, hm⟩ := fD_pr χ₀ hχ₀ i
    congrArg Prod.fst (closure_minimal (normalClosure_le_normal (N := (x57 h0 hm).ker)
      (singleton_subset_iff.mpr (Prod.ext (hDR i) (by change dc (mk R) = 1; rw [show mk R = 1 from
        (eq_one_iff R).mpr (_root_.subset_closure (subset_normalClosure rfl)), map_one]))))
      (isClosed_singleton.preimage (hc.prodMk hχ₀)) hx : _ = (1 : ZpSemidirect p q))
  choose zt hzt using fun j => dMk_s p q g (z j)
  have hR1 : fpPrj p (2 * g) 1 R = 1 := (eq_one_iff _).mpr (by
    have hcp m f : commPairProd m f ∈ qCentral p (FreeGroup (Fin (2 * g))) 1 := by
      induction m with | zero => exact one_mem _ | succ _ ih =>
        exact mul_mem ih (q34 _ trivial)
    rw [demushkinWord, dif_pos (by omega)]
    exact mul_mem (x31 hq.out _ 1 (q17 trivial)) (hcp g _))
  let L1 := pr_02 _ (fpP_c _ _ 1) hR1
  have hcl := x0e (pr_19 _ (fpP_c _ _ 1) hR1)
    (Quotient.ind fun w => ⟨mk (of w), rfl⟩) hzg
  have hztg u : u ∈ Subgroup.closure (range fun j => (zt j).1 1) := by
    have hu : u ∈ (Subgroup.closure (range fun j => L1 (z j))).topologicalClosure :=
      hcl.symm ▸ trivial
    change u ∈ _root_.closure _ at hu; rwa [(isClosed_discrete _).closure_eq, SetLike.mem_coe,
      show (fun j => L1 (z j)) = _ from funext fun j => congrArg L1 (hzt j).symm] at hu
  let φ := x06 zt hztg; let e1 := φ.toMulEquiv.toMonoidHom
  let e2 := φ.symm.toMulEquiv.toMonoidHom; let χ₁ := χ₀.comp e1
  have hχ₁ : Continuous χ₁ := hχ₀.comp φ.continuous
  have hφR : e1 R ∈ demushkinRelSub p q g := (eq_one_iff _).mp
    ((mDW_r q hg (mk.comp ((fpLft zt).comp of))).trans
      ((congrArg (demushkinRelator q _) (funext fun _ =>
        (congrArg mk (fpL_g zt _)).trans (hzt _))).trans hzr))
  have hDφ j : q01 χ₁ j R = 0 := by
    have hi k : (∑ i, q01 χ₀ i (e1 (gn k)) * q01 χ₁ j (e2 (gn i))) =
        if k = j then 1 else 0 := by
      have hc := q26 hχ₁ (φ := e2) φ.symm.continuous j (e1 (gn k))
      rwa [show e2 (e1 _) = _ from φ.symm_apply_apply _, show χ₁.comp e2 = χ₀ from MonoidHom.ext
        fun u => congrArg χ₀ (φ.apply_symm_apply u), (fD_pr χ₁ hχ₁ j).2.2.1, eq_comm] at hc
    rw [show q01 χ₁ j R = ∑ k, q01 χ₁ k R * if k = j then 1 else 0 by simp]
    simp_rw [← hi, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, ← q26 hχ₀ (φ := e1) φ.continuous i R, hDk i _ hφR, zero_mul]
  exact fun j => ((congrArg χ₀ (fpL_g zt j)).trans (congrArg dc (hzt j))) ▸
    (x27 hg hχ₁).mp hDφ j

end ProPDemushkinLifting

section ProPDemushkinMain

open Multiplicative Function
open Pi (single single_apply)
open Finset (sum_congr sum_comm sum_add_distrib sum_neg_distrib sum_mul mul_sum sum_induction)
open Set (range singleton_subset_iff range_subset_iff mem_range_self)
open Subgroup (normalClosure normalClosure_le_normal subset_normalClosure list_prod_mem mem_top
  is_normal_topologicalClosure isClosed_topologicalClosure closure_le subset_closure)
open QuotientGroup (mk mk' eq_one_iff lift_mk mk_surjective mk_mul mk_inv)
open FreeGroup (of lift lift_apply_of ext_hom induction_on)

/-- Discrete topology on `HeisenbergFp p`. -/
instance instTopologicalSpaceHeisenbergFp (p : ℕ) : TopologicalSpace (HeisenbergFp p) := ⊥

/-- `HeisenbergFp p` carries the discrete topology. -/
instance instDiscreteTopologyHeisenbergFp (p : ℕ) : DiscreteTopology (HeisenbergFp p) := ⟨rfl⟩
private lemma pr_16 {p : ℕ} (g z : HeisenbergFp p)
    (hz : z ∈ heisenbergCenter p) : g * z * g⁻¹ = z := by
  rcases g with ⟨a, b, c⟩; rcases z with ⟨_, _, w⟩; rcases hz with ⟨rfl, rfl⟩
  exact Prod.ext (by change a + 0 + -a = 0; ring) (Prod.ext (by change b + 0 + -b = 0; ring)
    (by change c + w + a * 0 + (-c + a * b) + (a + 0) * -b = w; ring))
private instance instNormalHeisenbergCenter (p : ℕ) : (heisenbergCenter p).Normal :=
  ⟨fun z hz g => (pr_16 g z hz).symm ▸ hz⟩
private lemma w0a {p : ℕ} (u v : HeisenbergFp p) :
    groupComm u v = (0, 0, u.1 * v.2.1 - u.2.1 * v.1) := by
  rcases u with ⟨a, b, c⟩; rcases v with ⟨x, y, z⟩
  exact Prod.ext (by change -a + -x + a + x = 0; ring) (Prod.ext
    (by change -b + -y + b + y = 0; ring) (by change -c + a * b + (-z + x * y) + -a * -y + c +
      (-a + -x) * b + z + (-a + -x + a) * y = _; ring))
private abbrev q33 (p n : ℕ) := Multiplicative (Fin n → ZMod p)
private instance s5_instTopAbV (p n : ℕ) : TopologicalSpace (q33 p n) := ⊥
private instance s5_instDiscAbV (p n : ℕ) : DiscreteTopology (q33 p n) := ⟨rfl⟩
private lemma w16 {p n : ℕ} [Fact p.Prime] (v : q33 p n) : v ^ p = 1 :=
  toAdd.injective (funext fun _ => by simp [nsmul_eq_mul])
private lemma q09 (p n : ℕ) [Fact p.Prime] : Nat.card (q33 p n) = p ^ n := by
  rw [Nat.card_congr toAdd]; simp
private lemma x6a (p n k : ℕ) [Fact p.Prime] : ∃ m, Nat.card (FreePQuot p n k) = p ^ m :=
  by simpa only [pow_one] using x24 p (s := 1) le_rfl n k
private lemma x16 {p q : ℕ} [h : Fact (p ∣ q)] {G : Type*} [Monoid G] {x : G}
    (e : x ^ p = 1) : x ^ q = 1 := let ⟨_, d⟩ := h.out; by rw [d, pow_mul, e, one_pow]
private abbrev q0a (q k : ℕ) {H : Type*} [Group H] : H →* H ⧸ qCentral q H k := mk' _
private lemma q07 {q k : ℕ} {H : Type*} [Group H] {x : H} (hx : x ∈ qCentral q H k) :
    q0a q k x = 1 := (eq_one_iff x).mpr hx
private lemma q06 {q k : ℕ} {H : Type*} [Group H] {x y : H} :
    x * y⁻¹ ∈ qCentral q H k ↔ q0a q k x = q0a q k y := by
  rw [← eq_one_iff, mk_mul, mk_inv, mul_inv_eq_one]; rfl
private lemma q04 {q k : ℕ} {H : Type*} [Group H] {x : H} (hx : x ∈ qCentral q H k)
    (v : H ⧸ qCentral q H (k + 1)) : q0a q (k + 1) x * v = v * q0a q (k + 1) x := by
  obtain ⟨y, rfl⟩ := mk_surjective v; exact mul_inv_eq_one.mp
    ((congrArg (q0a q (k + 1)) (by simp only [mul_inv_rev, mul_assoc, groupComm, inv_inv])).trans
      (q07 (gC_L (inv_mem hx) y⁻¹)))
private lemma w14 {G : Type*} [Group G] [TopologicalSpace G] {s : Set G} {H : Subgroup G}
    [H.Normal] (hc : IsClosed (H : Set G)) (hs : s ⊆ H) :
    closure (normalClosure s : Set G) ⊆ H :=
  closure_minimal (normalClosure_le_normal hs) hc
private def x7e {G : Type*} [Group G] (ψ : G →* G) (S : Subgroup G)
    (hcj : ∀ t {u}, u ∈ S → t * u * t⁻¹ ∈ S) : Subgroup G where
  carrier := {u | u * (ψ u)⁻¹ ∈ S}
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one, inv_one, mul_one, one_mem]
  mul_mem' {a _} ha hb := by simpa [mul_assoc] using mul_mem ha (hcj (ψ a) hb)
  inv_mem' {a} ha := by simpa [mul_assoc] using hcj a⁻¹ (inv_mem ha)
private lemma x9a {p n j k : ℕ} (hjk : j ≤ k) {x : FreeProP p n} (hx : x.1 k = 1) :
    x ∈ (fpPrj p n j).ker := (pr_11 hjk x).symm.trans (hx.symm ▸ map_one _)
private lemma s5_nhds {p n : ℕ} {U : Set (FreeProP p n)} (hU : IsOpen U) {x : FreeProP p n}
    (hx : x ∈ U) : ∃ k, ∀ {y : FreeProP p n} {K}, k ≤ K → y.1 K = x.1 K → y ∈ U := by
  obtain ⟨k, hk⟩ := pr_08
    ((hU.preimage (continuous_id.mul continuous_const)).mem_nhds (by
        simpa only [Set.mem_preimage, Pi.mul_apply, id_eq, one_mul] using hx))
  exact ⟨k, fun {y _} hle h =>
    by simpa using hk (x9a hle (x := y * x⁻¹) (mul_inv_eq_one.mpr h))⟩
private lemma x81 {p q g : ℕ} [Fact (p ∣ q)] {A : Type*} [CommGroup A]
    (hexp : ∀ a : A, a ^ p = 1) (f : FreeProP p (2 * g) →* A) :
    f (freeProPOf p (2 * g) (demushkinWord q g)) = 1 := by
  have hcp : ∀ m, f (freeProPOf p (2 * g) (commPairProd m fun k =>
      if h : k < 2 * g then of ⟨k, h⟩ else 1)) = 1 := Nat.rec (map_one _) fun _ ih => by
    have cm (a b : A) : a⁻¹ * b⁻¹ * a * b = 1 := by
      rw [mul_comm a⁻¹, inv_mul_cancel_right, inv_mul_cancel]
    simp only [commPairProd, groupComm, map_mul, map_inv, ih, one_mul, cm]
  unfold demushkinWord; split_ifs <;> simp [hcp, x16 (q := q) (hexp _)]

/-- Existence of a continuous surjective `HeisenbergFp p` quotient centralizing `π.ker`. -/
def HasHeisenbergLift (p : ℕ) {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] (π : G →* H) : Prop :=
  ∃ ψ : G →* HeisenbergFp p,
    Continuous ψ ∧ Function.Surjective ψ ∧ ∀ x ∈ π.ker, ψ x ∈ heisenbergCenter p
private lemma x89 {p n : ℕ} [hp : Fact p.Prime] (hodd : Odd p)
    {r w : FreeProP p n}
    (hw : w ∈ (Subgroup.normalClosure ({r} : Set (FreeProP p n))).topologicalClosure)
    {ψ : FreeProP p n →* HeisenbergFp p} (hψ : Continuous ψ)
    (hψr : ψ r ∈ heisenbergCenter p) (hψw : ψ w ≠ 1) :
    (Subgroup.normalClosure ({w} : Set (FreeProP p n))).topologicalClosure =
      (Subgroup.normalClosure ({r} : Set (FreeProP p n))).topologicalClosure := by
  let Nr := normalClosure ({r} : Set (FreeProP p n))
  let Nw := normalClosure ({w} : Set (FreeProP p n)); have _ := is_normal_topologicalClosure Nr
  have _ := is_normal_topologicalClosure Nw
  refine le_antisymm (w14 (isClosed_topologicalClosure Nr) (singleton_subset_iff.mpr hw))
    (w14 (isClosed_topologicalClosure Nw) (singleton_subset_iff.mpr ?_))
  obtain ⟨k0, hk0⟩ := pr_08 (((isOpen_discrete {1}).preimage hψ).mem_nhds (map_one ψ))
  refine mem_closure_iff.mpr fun U hU hrU => ?_
  obtain ⟨k1, hk1⟩ := s5_nhds hU hrU; let K := max k0 k1
  obtain ⟨y, hyw : y.1 K = w.1 K, hyNr⟩ := mem_closure_iff.mp hw _
    ((isOpen_discrete {w.1 K}).preimage (fpP_c p n K)) rfl
  have hψeq : ψ y = ψ w := mul_inv_eq_one.mp <| by
    rw [← map_inv, ← map_mul]
    exact hk0 (x9a (le_max_left _ _) (x := y * w⁻¹) (mul_inv_eq_one.mpr hyw))
  let Mw := normalClosure ({w.1 K} : Set (FreePQuot p n K))
  let f := (mk' Mw).comp (fpPrj p n K); have hfy1 : f y = 1 := (eq_one_iff _).mpr
    (show y.1 K ∈ Mw from hyw ▸ subset_normalClosure rfl)
  have hfr : ∀ j, f r ∈ qCentral p _ j := Nat.rec trivial fun j ih => by
    let π := q0a p (j + 1) (H := FreePQuot p n K ⧸ Mw)
    let Mj : Subgroup (FreeProP p n) :=
      { carrier := {u | ∃ e : ℤ, ψ u = ψ r ^ e ∧ π (f u) = π (f r) ^ e}
        one_mem' := ⟨0, by simp, by simp⟩
        inv_mem' := fun ⟨e, a, b⟩ => ⟨-e, by simp [a], by simp [b]⟩
        mul_mem' := fun ⟨d, a, b⟩ ⟨e, u, v⟩ =>
          ⟨d + e, by simp [a, u, zpow_add], by simp [b, v, zpow_add]⟩ }
    have : Mj.Normal := ⟨fun _ ⟨e, h1, h2⟩ g => ⟨e, by
      rw [map_mul, map_mul, map_inv, h1]; exact pr_16 _ _ (zpow_mem hψr e), by
      rw [map_mul f, map_mul f, map_inv f, map_mul, map_mul, map_inv, h2,
        ← (Commute.zpow_left (q04 ih (π (f g))) e).eq, mul_inv_cancel_right]⟩⟩
    obtain ⟨e, hψy, hfy⟩ : y ∈ Mj := normalClosure_le_normal
      (singleton_subset_iff.mpr (⟨1, (zpow_one _).symm, (zpow_one _).symm⟩ : r ∈ Mj)) hyNr
    obtain ⟨a, b, hab⟩ : IsCoprime e p :=
      ((Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr fun ⟨c, hc⟩ => hψw <| by
        rw [← hψeq, hψy, hc, zpow_mul, zpow_natCast, hFp_p p hodd, one_zpow]).symm
    rw [hfy1, map_one] at hfy; refine (eq_one_iff _).mp ?_
    change π (f r) = 1; rw [← zpow_one (π (f r)), ← hab, zpow_add, mul_comm a, mul_comm b,
      zpow_mul, zpow_mul, ← hfy, zpow_natCast, ← map_pow, q07 (q17 ih),
      one_zpow, one_zpow, one_mul]
  obtain ⟨mF, hmF⟩ := x6a p n K
  have hmul := Subgroup.card_mul_index Mw; rw [Subgroup.index_eq_card, hmF] at hmul
  obtain ⟨mQ, _, hmQ⟩ := (Nat.dvd_prime_pow hp.out).mp ⟨_, hmul.symm.trans (mul_comm ..)⟩
  have _ := Subgroup.Normal.map (inferInstance : Nw.Normal) _ (w19 p n K)
  obtain ⟨z, hzNw, hzK⟩ := normalClosure_le_normal (N := Nw.map (fpPrj p n K))
    (singleton_subset_iff.mpr ⟨w, subset_normalClosure rfl, rfl⟩)
    ((eq_one_iff _).mp <| (x4c mQ hmQ ▸ hfr mQ : f r ∈ (⊥ : Subgroup _)))
  exact ⟨z, hk1 (le_max_right _ _) hzK, hzNw⟩
private noncomputable def s5_ab (p q g : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    DemushkinGroup p q g →* q33 p (2 * g) :=
  pr_02 (fpLFn (q09 p _) fun i => ofAdd (single i 1))
    (pr_13 (q09 p _) _) (x81 w16 _)
private lemma x17 (p q g : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    Continuous (s5_ab p q g) := (pr_13 (q09 p _) _).quotient_lift _
private lemma x6b {p n m : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    (f : G →* q33 p n) (x : Fin m → G) (e : Fin m → ZMod p) :
    toAdd (f (List.ofFn fun i => x i ^ (e i).val).prod) =
      ∑ i, e i • toAdd (f (x i)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]; ext j
  simp only [Finset.sum_apply, comp_def, map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul,
    Pi.natCast_apply, ZMod.natCast_zmod_val, smul_eq_mul, Pi.mul_apply]
private lemma x0d {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G] (f : G →* q33 p n)
    (x : Fin n → G) (hx : ∀ i, f (x i) = ofAdd (single i 1)) (v : q33 p n) :
    f (List.ofFn fun i => x i ^ (toAdd v i).val).prod = v :=
  toAdd.injective <| (x6b f x _).trans <| funext fun _ => by simp [hx, single_apply]
private lemma x5d (p q g : ℕ) [hp : Fact p.Prime] [Fact (p ∣ q)] :
    (∀ i, s5_ab p q g (demushkinGen p q g i) = ofAdd (single i 1)) ∧
    (∀ x, demushkinMk p q g x ∈ (s5_ab p q g).ker ↔ x.1 1 = 1) := by
  have hgen : ∀ i, s5_ab p q g (demushkinGen p q g i) = ofAdd (single i 1) :=
    pr_09 (q09 p (2 * g)) fun i => ofAdd (single i 1)
  let φ0 : FreeGroup _ →* q33 p (2 * g) := lift fun i => ofAdd (single i 1)
  let α : FreePQuot p (2 * g) 1 →* _ := QuotientGroup.lift _ φ0 <| (closure_le _).mpr <| by
    rintro _ (⟨y, _, rfl⟩ | ⟨_, _, _, rfl⟩)
    · exact (map_pow φ0 y p).trans (w16 _)
    · change φ0 _ = 1; simp only [groupComm, map_mul, map_inv, inv_mul_cancel_comm, inv_mul_cancel]
  have hα : ∀ z, α (z.1 1) = s5_ab p q g (demushkinMk p q g z) := DFunLike.congr_fun <|
    fpExt (φ := α.comp (fpPrj p _ 1))
      (ψ := (s5_ab p q g).comp (demushkinMk ..))
      ((continuous_of_discreteTopology (f := α)).comp (fpP_c ..))
      ((x17 p q g).comp (dMk_c ..)) fun i => by
        change α (mk (of i)) = s5_ab p q g (demushkinGen p q g i)
        rw [hgen]; exact lift_apply_of
  have hαs : Surjective α := fun v => ⟨_, x0d α (fun i => mk (of i))
      (fun _ => lift_apply_of) v⟩
  refine ⟨hgen, fun x => ⟨fun hx => ?_, fun hx => (hα x).symm.trans (hx ▸ map_one α)⟩⟩
  let _ : CommGroup (FreePQuot p (2 * g) 1) :=
    { (inferInstance : Group _) with mul_comm := Quotient.ind fun _ => q04 (k := 0) trivial }
  have hexp : ∀ a : FreePQuot p (2 * g) 1, a ^ p = 1 :=
    Quotient.ind fun w => q07 (q17 (mem_top w))
  have hle : Nat.card (FreePQuot p (2 * g) 1) ≤ Nat.card (q33 p (2 * g)) := by
    let gf (i : Fin (2 * g)) : FreePQuot p (2 * g) 1 := mk (of i)
    have ht : Subgroup.closure (range gf) = ⊤ := top_unique <| Quotient.ind fun w _ =>
      induction_on w (one_mem _) (fun i => subset_closure ⟨i, rfl⟩) (fun _ => inv_mem) fun _ _ =>
        mul_mem
    simpa [ht, q09] using x0a hexp hp.out.pos gf
  obtain ⟨r, hr⟩ := x6a p (2 * g) 1
  have _ := Nat.finite_of_card_ne_zero (hr ▸ pow_ne_zero r hp.out.ne_zero)
  let _ := Fintype.ofFinite (FreePQuot p (2 * g) 1); let _ := Fintype.ofFinite (q33 p (2 * g))
  exact ((Fintype.bijective_iff_surjective_and_card α).mpr ⟨hαs, by
    simpa only [← Nat.card_eq_fintype_card] using
      le_antisymm hle (Nat.card_le_card_of_surjective α hαs)⟩).1 ((hα x).trans hx)
private def fpRet (p g : ℕ) : FreeProP p (2 * g) →* FreeProP p 2 :=
  fpLft fun i => if h : i.1 < 2 then freeProPGen p 2 ⟨i.1, h⟩ else 1
private def fRet2 (g : ℕ) : FreeGroup (Fin (2 * g)) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun i => if h : i.1 < 2 then FreeGroup.of ⟨i.1, h⟩ else 1
private lemma pr_18 (p g : ℕ) (w : FreeGroup (Fin (2 * g))) :
    fpRet p g (freeProPOf p (2 * g) w) = freeProPOf p 2 (fRet2 g w) :=
  DFunLike.congr_fun (ext_hom ((fpRet p g).comp (freeProPOf p (2 * g)))
    ((freeProPOf p 2).comp (fRet2 g)) fun i => by
      change fpLft _ (freeProPGen p _ i) = freeProPOf p 2 (fRet2 g _)
      rw [fpL_g, fRet2, lift_apply_of]; split_ifs <;> rfl) w
private lemma x5c {p n : ℕ} [Fact p.Prime] (f : Fin n → FreeProP p n)
    (hgen : ∀ u : FreePQuot p n 1, u ∈ Subgroup.closure (range fun i => (f i).1 1)) :
    ∃ φ : FreeProP p n ≃ₜ* FreeProP p n, ∀ i, φ (freeProPGen p n i) = f i :=
  ⟨x06 f hgen, fpL_g f⟩
private lemma x9b {p q g : ℕ} [hp : Fact p.Prime] [hq : Fact (p ∣ q)]
    (hg : 1 ≤ g) {π : DemushkinGroup p q g →* DemushkinGroup p q 1}
    (hπc : Continuous π) (hπs : Function.Surjective π) :
    ∃ φ : FreeProP p (2 * g) ≃ₜ* FreeProP p (2 * g),
      ∀ x, π (demushkinMk p q g (φ x)) = demushkinMk p q 1 (fpRet p g x) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; let mkG := demushkinMk p q g
  obtain ⟨habG_g, habG_k⟩ := x5d p q g; have habH_g := (x5d p q 1).1
  obtain ⟨u0, hz0⟩ := (hπs.comp (dMk_s p q g)) (demushkinGen p q 1 0)
  obtain ⟨u1, hz1⟩ := (hπs.comp (dMk_s p q g)) (demushkinGen p q 1 1)
  let z0 := mkG u0; let z1 := mkG u1; let abL x := toAdd (s5_ab p q g x)
  let abH y : Fin 2 → ZMod p := toAdd (s5_ab p q 1 y)
  let mkLin {a b} (f : Fin a → Fin b → ZMod p) : (Fin a → ZMod p) →ₗ[ZMod p] (Fin b → ZMod p) :=
    ⟨⟨fun v => ∑ i, v i • f i, fun _ _ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]⟩,
      fun _ _ => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]⟩
  let πL := mkLin fun i => abH (π (demushkinGen p q g i))
  let πM : q33 p (2 * g) →* q33 p 2 := AddMonoidHom.toMultiplicative πL.toAddMonoidHom
  have hπeq : ∀ x, πL (abL x) = abH (π x) := Quotient.ind fun u => congrArg toAdd <|
    DFunLike.congr_fun (fpExt (φ := πM.comp ((s5_ab p q g).comp mkG))
      (ψ := (s5_ab p q 1).comp (π.comp mkG)) ((continuous_of_discreteTopology (f := πM)).comp
        ((x17 p q g).comp (dMk_c ..)))
      ((x17 p q 1).comp (hπc.comp (dMk_c ..))) fun i => toAdd.injective <| by
        change πL (abL (demushkinGen p q g i)) = abH (π (demushkinGen p q g i))
        simp [πL, mkLin, abL, habG_g, single_apply]) u
  have hπz (a b : ZMod p) : a • πL (abL z0) + b • πL (abL z1) = ![a, b] := funext fun j => by
    fin_cases j <;> simp [hπeq, abH, show π z0 = _ from hz0, show π z1 = _ from hz1, habH_g]
  have hfr : Module.finrank (ZMod p) (LinearMap.ker πL) = 2 * g - 2 := by
    have hs : Surjective πL := fun v => ⟨v 0 • abL z0 + v 1 • abL z1, by
      rw [map_add, map_smul, map_smul, hπz]; ext j; fin_cases j <;> rfl⟩
    have h := LinearMap.finrank_range_add_finrank_ker πL
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h; simp only [Module.finrank_fin_fun] at h
    omega
  let bK := Module.finBasisOfFinrankEq (ZMod p) (LinearMap.ker πL) hfr
  let G0 := (Subgroup.closure ({z0, z1} : Set _)).topologicalClosure
  let C := (Submodule.span (ZMod p) ({abL z0, abL z1} : Set _)).toAddSubgroup.toSubgroup
  have hlift : ∀ i, ∃ w, mkG w ∈ π.ker ∧ abL (mkG w) = (bK i).1 := fun i => by
    let z' := (List.ofFn fun k => demushkinGen p q g k ^ ((bK i).1 k).val).prod
    have hz' : abL z' = (bK i).1 := congrArg toAdd (x0d _ _ habG_g (ofAdd (bK i).1))
    obtain ⟨u, huG0, huπ⟩ : ∃ u ∈ G0, π u = π z' := closure_minimal
      ((closure_le (G0.map π)).mpr <| range_subset_iff.mpr <| Fin.cases
        ⟨z0, subset_closure (subset_closure (Or.inl rfl)), hz0⟩
        (Fin.cases ⟨z1, subset_closure (subset_closure (Or.inr rfl)), hz1⟩ fun j => j.elim0))
      (isClosed_closure.isCompact.image hπc).isClosed
      (show π z' ∈ ((Subgroup.closure _).topologicalClosure : Subgroup _) from
        (dG_tC p q 1).symm ▸ trivial)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp <| closure_minimal
      ((closure_le (C.comap (s5_ab p q g))).mpr <| by
        rintro _ (rfl | rfl)
        exacts [Submodule.subset_span (Or.inl rfl), Submodule.subset_span (Or.inr rfl)])
      ((isClosed_discrete (C : Set (q33 p (2 * g)))).preimage (x17 p q g)) huG0
    have hab' : a • abL z0 + b • abL z1 = abL u := hab
    have h0 : ![a, b] = 0 := by
      rw [← hπz, ← πL.map_smul, ← πL.map_smul, ← πL.map_add, hab', hπeq, huπ, ← hπeq, hz']
      exact (bK i).2
    have hu0 : abL u = 0 := by
      rw [← hab', show a = 0 from congrFun h0 0,
        show b = 0 from congrFun h0 1]; simp only [zero_smul, add_zero]
    obtain ⟨w, hw⟩ := dMk_s p q g (z' * u⁻¹)
    exact ⟨w, by change π (mkG w) = 1; simp only [hw, map_mul, map_inv, huπ, mul_inv_cancel, mkG],
      by simp only [hw, map_mul, map_inv, toAdd_mul, hz', toAdd_inv, hu0, neg_zero, add_zero, abL,
          mkG]⟩
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  let zt : Fin (2 * (m + 1)) → FreeProP p (2 * (m + 1)) :=
    Fin.cases u0 (Fin.cases u1 fun i => Classical.choose (hlift i))
  have hK : ∀ i, abL (mkG (Classical.choose (hlift i))) = (bK i).1 :=
    fun i => (Classical.choose_spec (hlift i)).2
  have hls : Surjective (mkLin fun j => abL (mkG (zt j))) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨(injective_iff_map_eq_zero _).mpr fun d hd =>
      by
        change ∑ j : Fin (2 * m + 2), d j • abL (mkG (zt j)) = 0 at hd
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hd
        have hπd := congrArg πL hd; have hb0 : ∀ i, πL (bK i).1 = 0 := fun i => (bK i).2
        simp only [map_add, map_smul, map_sum, show zt (Fin.succ 0) = u1 from rfl, zt,
          Fin.cases_zero, Fin.cases_succ, hK, hb0, smul_zero, Finset.sum_const_zero, add_zero,
          map_zero, show mkG u0 = z0 from rfl, show mkG u1 = z1 from rfl, hπz] at hπd
        have d0 : d 0 = 0 := congrFun hπd 0; have d1 : d (Fin.succ 0) = 0 := congrFun hπd 1
        refine funext (Fin.cases d0 (Fin.cases d1 (Fintype.linearIndependent_iff.mp
          bK.linearIndependent _ (Subtype.ext ((AddSubmonoidClass.coe_finsetSum _ _).trans ?_)))))
        simp only [zt, Fin.cases_zero, Fin.cases_succ, d0, d1, zero_smul, zero_add, hK] at hd
        exact hd, rfl⟩).2
  obtain ⟨φ, hφg⟩ := x5c zt <| Quotient.ind fun w => by
    obtain ⟨e, he⟩ := hls (abL (mkG (freeProPOf p _ w)))
    let w' : FreeProP p (2 * (m + 1)) := (List.ofFn fun j => zt j ^ (e j).val).prod
    have hkw : w'.1 1 = mk w := mul_inv_eq_one.mp <| (habG_k (w' * (freeProPOf p _ w)⁻¹)).mp <|
      toAdd.injective <| by
        rw [map_mul, map_mul, map_inv, map_inv, toAdd_mul, toAdd_inv, toAdd_one, add_neg_eq_zero]
        exact (x6b ((s5_ab p q _).comp mkG) zt e).trans he
    change mk w ∈ _; rw [← hkw]; change fpPrj p _ 1 w' ∈ _
    simp only [w', map_list_prod, List.map_ofFn, comp_def, map_pow]
    exact list_prod_mem _ fun _ hy => let ⟨j, hj⟩ := List.mem_ofFn.mp hy
      hj ▸ pow_mem (subset_closure (mem_range_self j)) _
  refine ⟨φ, DFunLike.congr_fun <| fpExt
    (φ := π.comp (mkG.comp φ.toMonoidHom))
    (ψ := (demushkinMk p q 1).comp (fpRet p (m + 1)))
    (hπc.comp ((dMk_c ..).comp φ.continuous))
    ((dMk_c p q 1).comp (fpL_c _)) fun j => ?_⟩
  change π (mkG (φ _)) = demushkinMk p q 1 (fpRet p (m + 1) _)
  rw [hφg]; dsimp only [fpRet]; rw [fpL_g]
  refine Fin.cases hz0 (Fin.cases hz1 fun i => ?_) j
  rw [dif_neg (by simp), map_one]; exact (Classical.choose_spec (hlift i)).1
private noncomputable def fp2H (p : ℕ) [Fact p.Prime] :
    FreeProP p 2 →* HeisenbergFp p :=
  fpLFn (pr_06 p) fun i =>
    if i.1 = 0 then ((1 : ZMod p), (0 : ZMod p), (0 : ZMod p))
    else ((0 : ZMod p), (1 : ZMod p), (0 : ZMod p))
private lemma s5_f2H (p q : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    [hq : Fact (p ∣ q)] :
    let ψ := fp2H p
    Continuous ψ ∧ Function.Surjective ψ ∧
    ψ (freeProPOf p 2 (demushkinWord q 1)) = ((0 : ZMod p), (0 : ZMod p), (1 : ZMod p)) ∧
    ∀ x ∈ demushkinRelSub p q 1, ψ x ∈ heisenbergCenter p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; let ψ := fp2H p
  have hc : Continuous ψ := pr_13 _ _
  have hg0 : ψ (freeProPGen p 2 0) = (1, 0, 0) := pr_09 _ _ 0
  have hg1 : ψ (freeProPGen p 2 1) = (0, 1, 0) := pr_09 _ _ 1
  have hR : ψ (freeProPOf p 2 (demushkinWord q 1)) = (0, 0, 1) := by
    simp only [demushkinWord, commPairProd, Nat.reduceMul, Nat.zero_lt_succ, ↓reduceDIte, map_mul,
      map_pow, groupComm, map_inv, one_mul, x16 (q := q) (hFp_p p hodd _)]
    exact (w0a (ψ (freeProPGen p 2 0)) (ψ (freeProPGen p 2 1))).trans (by simp [hg0, hg1]; rfl)
  refine ⟨hc, fun ⟨a, b, c⟩ => ⟨freeProPGen p 2 1 ^ b.val * freeProPGen p 2 0 ^ a.val *
      freeProPOf p 2 (demushkinWord q 1) ^ c.val, by
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, hg1, hg0, hR, pr_01 p (0, 1, 0),
        pr_01 p (1, 0, 0), pr_01 p (0, 0, 1)]
      simp only [ZMod.natCast_zmod_val, mul_one, mul_zero, add_zero]
      exact Prod.ext (by change 0 + a + 0 = a; ring) (Prod.ext (by change b + 0 + 0 = b; ring)
        (by change 0 + 0 + 0 * 0 + c + (0 + a) * 0 = c; ring))⟩, hR,
    w14 (H := (heisenbergCenter p).comap ψ)
      ((isClosed_discrete (heisenbergCenter p : Set (HeisenbergFp p))).preimage hc)
      (singleton_subset_iff.mpr (show ψ _ ∈ heisenbergCenter p from hR.symm ▸ ⟨rfl, rfl⟩))⟩
private lemma x5b {p r m : ℕ} [hp : Fact p.Prime] (hrm : r < m) {G : Type*} [Group G]
    [TopologicalSpace G] {K : Subgroup G} [K.Normal] (hKc : IsClosed (K : Set G))
    (f : K →* q33 p m) (hfc : Continuous f) (hfs : Surjective f)
    (hcj : ∀ (g : G) (x : K),
      f ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩ = f x) :
    ¬ IsClosedNormalGenByLe G K r := fun ⟨y, hy⟩ => by
  have hyK : ∀ i, y i ∈ K := fun i =>
    SetLike.mem_coe.mp (hy ▸ subset_closure (subset_normalClosure ⟨i, rfl⟩))
  let S := Subgroup.closure (range fun i => f ⟨y i, hyK i⟩)
  let H : Subgroup G := (S.comap f).map K.subtype
  have : H.Normal := ⟨by rintro _ ⟨x, hx, rfl⟩ g; exact
    ⟨⟨_, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩, by change f _ ∈ S; rwa [hcj], rfl⟩⟩
  have hle : K ≤ H := fun u hu => w14 (H := H) (hKc.isClosedEmbedding_subtypeVal.isClosedMap _
      ((isClosed_discrete (S : Set (q33 p m))).preimage hfc))
    (range_subset_iff.mpr fun i => ⟨⟨y i, hyK i⟩, subset_closure ⟨i, rfl⟩, rfl⟩)
    (by change u ∈ (K : Set G) at hu; rwa [← hy] at hu)
  have htop : S = ⊤ := top_unique fun a _ => let ⟨x, hx⟩ := hfs a
    let ⟨x', hx', he⟩ := hle x.2; hx ▸ Subtype.ext he ▸ hx'
  have hc := x0a w16 hp.out.pos fun i => f ⟨y i, hyK i⟩
  rw [show Subgroup.closure _ = S from rfl, htop, Subgroup.card_top, q09] at hc
  exact (Nat.pow_lt_pow_right hp.out.one_lt hrm).not_ge hc

/-- Exact normal-generator dichotomy for kernels of genus-`g` to genus-`1` Demushkin surjections. -/
theorem normal_gen_demushkin_kernel_dichotomy (p q : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    [hq : Fact (p ∣ q)] {g : ℕ} (hg : 2 ≤ g)
    (π : DemushkinGroup p q g →* DemushkinGroup p q 1)
    (hπc : Continuous π) (hπs : Function.Surjective π) :
    let d := 2 * g - 2
    IsClosedNormalGenByLe (DemushkinGroup p q g) π.ker (d + 1) ∧
    ¬ IsClosedNormalGenByLe (DemushkinGroup p q g) π.ker (d - 1) ∧
    (IsClosedNormalGenByLe (DemushkinGroup p q g) π.ker d ↔ ¬ HasHeisenbergLift p π) := by
  have h0g : 0 < 2 * g := by omega
  have h1g : 1 < 2 * g := by omega
  have : NeZero p := ⟨hp.out.ne_zero⟩; let d := 2 * g - 2
  obtain ⟨φ, hφ⟩ := x9b (p := p) (q := q) (by omega) hπc hπs
  let α := (demushkinMk p q g).comp φ.toMonoidHom; let ret := fpRet p g
  let sec : FreeProP p 2 →* FreeProP p (2 * g) :=
    fpLft fun j => freeProPGen p (2 * g) ⟨j.1, by omega⟩
  let wj j := α (freeProPGen p (2 * g) j); let genK (i : Fin d) := wj ⟨i.1 + 2, by omega⟩
  have hαc : Continuous α := (dMk_c ..).comp φ.continuous
  have hαs : Surjective α := (dMk_s p q g).comp φ.surjective
  have hret_sec : ∀ u, ret (sec u) = u := DFunLike.congr_fun <| fpExt (φ := ret.comp sec)
    (ψ := MonoidHom.id _) ((fpL_c _).comp (fpL_c _)) continuous_id fun j =>
      by dsimp [ret, sec, fpRet]; rw [fpL_g, fpL_g, dif_pos j.2]
  have hker : ∀ u, α u ∈ π.ker ↔ ret u ∈ demushkinRelSub p q 1 := fun u => by
    change π (demushkinMk p q g (φ u)) = 1 ↔ _; rw [hφ]; exact eq_one_iff _
  have hge : ∀ k : Fin (2 * g), 2 ≤ k.1 → wj k ∈ π.ker := fun k hk => (hker _).mpr <| by
    dsimp [ret, fpRet]; rw [fpL_g, dif_neg (by omega)]; exact one_mem _
  have hKcl : IsClosed (π.ker : Set (DemushkinGroup p q g)) := isClosed_singleton.preimage hπc
  have hgen_w : ∀ w, (normalClosure ({ret w} : Set _)).topologicalClosure = demushkinRelSub p q 1 →
      (normalClosure (insert (α w) (range genK))).topologicalClosure = π.ker :=
    fun w hw => by
      let S := insert (α w) (range genK); let N := (normalClosure S).topologicalClosure
      have _ := is_normal_topologicalClosure (normalClosure S)
      have hNc := isClosed_topologicalClosure (normalClosure S)
      refine le_antisymm (w14 hKcl <| by
        rintro _ (rfl | ⟨i, rfl⟩)
        · exact (hker w).mpr (hw ▸ subset_closure (subset_normalClosure rfl))
        · exact hge _ (by dsimp; omega)) fun x hx => ?_
      obtain ⟨u, rfl⟩ := hαs x; let H := x7e (sec.comp ret) (N.comap α) fun t _ h =>
        Subgroup.Normal.conj_mem inferInstance _ h t
      have hsr : ∀ v, α (v * (sec (ret v))⁻¹) ∈ N := fun v => closure_minimal
        ((closure_le H).mpr <| range_subset_iff.mpr fun j => by
          change α (freeProPGen p _ j * (sec (fpLft _ (freeProPGen p _ j)))⁻¹) ∈ N
          rw [fpL_g]; by_cases hj : j.1 < 2
          · rw [dif_pos hj, fpL_g, mul_inv_cancel, map_one]; exact one_mem N
          · rw [dif_neg hj, map_one, inv_one, mul_one]; exact subset_closure
              (subset_normalClosure (Or.inr ⟨⟨j.1 - 2, by omega⟩,
                congrArg wj (Fin.ext (by dsimp; omega))⟩)))
        (hNc.preimage (hαc.comp (continuous_id.mul
          ((fpL_c _).comp (fpL_c _)).inv)))
        (show v ∈ ((Subgroup.closure (range (freeProPGen p (2 * g)))).topologicalClosure :
          Subgroup _) from (pr_04 p (2 * g)).symm ▸ trivial)
      have hsw : α (sec (ret w)) ∈ N := by
        simpa [map_mul, map_inv] using mul_mem (inv_mem (hsr w))
          (subset_closure (subset_normalClosure (Or.inl rfl)))
      simpa [map_mul, map_inv] using mul_mem (hsr u) (w14 (H := N.comap (α.comp sec))
        (hNc.preimage (hαc.comp (fpL_c _))) (singleton_subset_iff.mpr hsw)
        (show ret u ∈ ((normalClosure {ret w}).topologicalClosure : Subgroup _) from
          hw.symm ▸ (hker u).mp hx))
  have hf0c : Continuous ((fpLFn (q09 p d) fun j => ofAdd fun i =>
      if j.1 = i.1 + 2 then 1 else 0).comp φ.symm.toMonoidHom) :=
    (pr_13 (q09 p d) _).comp φ.symm.continuous
  let fAb := pr_02 _ hf0c (x81 (q := q) w16 _)
  have hfAb_c : Continuous fAb := hf0c.quotient_lift _
  have hfAb_s (v : q33 p d) : ∃ x ∈ π.ker, fAb x = v :=
    ⟨_, list_prod_mem _ fun _ hz => let ⟨_, hi⟩ := List.mem_ofFn.mp hz
        hi ▸ pow_mem (hge _ (by dsimp; omega)) _, x0d fAb genK (fun _ => by
        change fpLFn (q09 p d) _ (φ.symm (φ _)) = _
        rw [φ.symm_apply_apply, pr_09]
        exact congrArg ofAdd (funext fun _ => by
            simp only [Nat.add_right_cancel_iff, single_apply, eq_comm, Fin.ext_iff])) v⟩
  have hcj a x : fAb (a * x * a⁻¹) = fAb x := by
      simp only [map_mul, mul_comm (fAb a), map_inv, mul_inv_cancel_right]
  refine ⟨⟨Fin.snoc genK (α (sec (freeProPOf p 2 (demushkinWord q 1)))), by
      rw [Fin.range_snoc]; exact congrArg SetLike.coe (hgen_w _ (by rw [hret_sec]; rfl))⟩,
    x5b (by omega) hKcl (fAb.comp π.ker.subtype) (hfAb_c.comp continuous_subtype_val)
      (fun v => let ⟨x, hx, h⟩ := hfAb_s v; ⟨⟨x, hx⟩, h⟩) (fun a x => hcj a x.1),
    ⟨fun hd ⟨ψ, hψc, hψs, hψk⟩ => ?_, fun hno => ?_⟩⟩
  · let sn (x : q33 p d × HeisenbergFp p) : q33 p (d + 1) :=
      ofAdd (Fin.snoc (toAdd x.1) x.2.2.2)
    let fBig : π.ker →* q33 p (d + 1) := ⟨⟨fun x => sn (fAb x.1, ψ x.1),
        toAdd.injective <| funext <| Fin.lastCases (by simp [sn]; rfl) fun _ => by simp [sn]⟩,
        fun a b => toAdd.injective <| funext <| Fin.lastCases (by
          simp only [sn, toAdd_ofAdd, Fin.snoc_last, toAdd_mul, Pi.add_apply, Subgroup.coe_mul,
            map_mul]
          change (ψ a.1).2.2 + (ψ b.1).2.2 + (ψ a.1).1 * (ψ b.1).2.1 = _
          rw [(hψk _ b.2).2, mul_zero, add_zero]) fun _ => by simp [sn]⟩
    let w0 := wj ⟨0, h0g⟩; let w1 := wj ⟨1, h1g⟩; let ws := w0 ^ q * groupComm w0 w1
    have hw (k : Fin 2) : π (wj ⟨k.1, by omega⟩) = demushkinGen p q 1 k :=
      (hφ _).trans (congrArg _ (by dsimp [fpRet]; rw [fpL_g, dif_pos k.2]))
    have hws_k : ws ∈ π.ker := by
      simpa [ws, groupComm, show π w0 = _ from hw 0, show π w1 = _ from hw 1, demushkinRelator,
        commPairProd] using dG_rl p q (g := 1) le_rfl
    have hws_ne : (ψ ws).2.2 ≠ 0 := fun h0 => by
      have hdet : (ψ w0).1 * (ψ w1).2.1 - (ψ w0).2.1 * (ψ w1).1 = 0 := by
        rwa [show ψ ws = groupComm (ψ w0) (ψ w1) by
          simp only [ws, groupComm, map_mul, map_pow,
            map_inv, x16 (q := q) (hFp_p p hodd _), one_mul], w0a] at h0
      have hnz {a b : ZMod p} (h : ¬(a = 0 ∧ b = 0)) : -b ≠ 0 ∨ a ≠ 0 :=
        if ha : a = 0 then Or.inl (neg_ne_zero.mpr fun hb => h ⟨ha, hb⟩) else Or.inr ha
      obtain ⟨c1, c2, hne, hv0, hv1⟩ : ∃ c1 c2 : ZMod p, (c1 ≠ 0 ∨ c2 ≠ 0) ∧
          c1 * (ψ w0).1 + c2 * (ψ w0).2.1 = 0 ∧ c1 * (ψ w1).1 + c2 * (ψ w1).2.1 = 0 :=
        if h00 : (ψ w0).1 = 0 ∧ (ψ w0).2.1 = 0 then
          if h11 : (ψ w1).1 = 0 ∧ (ψ w1).2.1 = 0 then
            ⟨1, 0, Or.inl one_ne_zero, by simp [h00.1, h00.2], by simp [h11.1, h11.2]⟩
          else ⟨-(ψ w1).2.1, (ψ w1).1, hnz h11, by
              simp only [h00.1, mul_zero, h00.2, add_zero], by ring⟩
        else ⟨-(ψ w0).2.1, (ψ w0).1, hnz h00, by ring, by rw [← hdet]; ring⟩
      let mk1 (z : ZMod p) : q33 p 1 := ofAdd fun _ => z; let χ : HeisenbergFp p →* q33 p 1 :=
        ⟨⟨fun h => mk1 (c1 * h.1 + c2 * h.2.1), congrArg mk1 (by change c1 * 0 + c2 * 0 = 0; ring)⟩,
          fun a b => toAdd.injective <| funext fun _ => by
            change c1 * (a.1 + b.1) + c2 * (a.2.1 + b.2.1) =
              c1 * a.1 + c2 * a.2.1 + (c1 * b.1 + c2 * b.2.1); ring⟩
      have hχ0 := DFunLike.congr_fun <| fpExt (φ := χ.comp (ψ.comp α)) (ψ := 1)
        ((continuous_of_discreteTopology (f := χ)).comp (hψc.comp hαc)) continuous_const fun j => by
          change mk1 (c1 * (ψ (wj j)).1 + c2 * (ψ (wj j)).2.1) = mk1 0; refine congrArg mk1 ?_
          rcases (show j.1 = 0 ∨ j.1 = 1 ∨ 2 ≤ j.1 by omega) with h | h | hj
          · rwa [show j = ⟨0, h0g⟩ from Fin.ext h]
          · rwa [show j = ⟨1, h1g⟩ from Fin.ext h]
          · simp only [(hψk _ (hge j hj)).1, mul_zero, (hψk _ (hge j hj)).2, add_zero]
      have hev (y : HeisenbergFp p) : c1 * y.1 + c2 * y.2.1 = 0 := let ⟨u, hu⟩ := hψs.comp hαs y
        by simpa [χ, mk1, show ψ (α u) = y from hu] using congrFun (congrArg toAdd (hχ0 u)) 0
      exact hne.elim (fun h => h (by simpa only [mul_one, mul_zero, add_zero] using hev (1, 0, 0)))
        fun h => h (by simpa only [mul_zero, mul_one, zero_add] using hev (0, 1, 0))
    refine x5b (Nat.lt_succ_self d) hKcl fBig
      ((continuous_of_discreteTopology (f := sn)).comp
        ((hfAb_c.comp continuous_subtype_val).prodMk (hψc.comp continuous_subtype_val)))
      (fun v => by
        obtain ⟨x, hx, hfx⟩ := hfAb_s (ofAdd (Fin.init (toAdd v)))
        let t := (toAdd v (Fin.last d) - (ψ x).2.2) * (ψ ws).2.2⁻¹
        have hw1 : fAb ws = 1 := by
          simp only [ws, groupComm, map_mul, map_pow, map_inv,
            x16 (q := q) (w16 (fAb w0)), one_mul]; simp only [inv_mul_cancel_comm,
            inv_mul_cancel]
        refine ⟨⟨x, hx⟩ * ⟨ws, hws_k⟩ ^ t.val, toAdd.injective ?_⟩
        rw [map_mul, map_pow, toAdd_mul, toAdd_pow]; refine funext (Fin.lastCases ?_ fun _ => ?_)
        · rw [Pi.add_apply, Pi.smul_apply]
          simp [fBig, sn, nsmul_eq_mul, t, mul_assoc, inv_mul_cancel₀ hws_ne]
        · simp [fBig, sn, hfx, hw1, Fin.init])
      (fun a x => by
        change sn (fAb (a * x.1 * a⁻¹), ψ (a * x.1 * a⁻¹)) = sn (fAb x.1, ψ x.1)
        rw [hcj, map_mul, map_mul, map_inv, pr_16 _ _ (hψk _ x.2)]) hd
  · let R' := φ.symm (freeProPOf p (2 * g) (demushkinWord q g))
    have hR' : α R' = 1 := (eq_one_iff _).mpr <|
      (φ.apply_symm_apply _).symm ▸ subset_closure (subset_normalClosure rfl)
    obtain ⟨h2c, h2s, h2R, h2r⟩ := s5_f2H p q hodd
    have hc : Continuous ((fp2H p).comp (ret.comp φ.symm.toMonoidHom)) :=
      h2c.comp ((fpL_c _).comp φ.symm.continuous)
    have h := hgen_w R' <| x89 hodd
      ((hker R').mp (by change π _ = 1; simp only [hR', map_one])) h2c (h2R.symm ▸ ⟨rfl,
        rfl⟩) fun h1 => hno
        ⟨pr_02 _ hc h1, hc.quotient_lift _, fun y => let ⟨u, hu⟩ := h2s y; ⟨α (sec u), by
          change fp2H p (ret (φ.symm (φ _))) = _
          rw [φ.symm_apply_apply, hret_sec, hu]⟩, fun x hx => let ⟨u, hu⟩ := hαs x; hu ▸ by
          change fp2H p (ret (φ.symm (φ u))) ∈ _
          rw [φ.symm_apply_apply]; exact h2r _ ((hker u).mp (hu.symm ▸ hx))⟩
    rw [hR', show normalClosure (insert 1 (range genK)) = normalClosure (range genK) from
      le_antisymm (normalClosure_le_normal <| by
        rintro _ (rfl | hi); exacts [one_mem _, subset_normalClosure hi])
        (Subgroup.normalClosure_mono (Set.subset_insert ..))] at h
    exact ⟨genK, congrArg SetLike.coe h⟩
private def s5_bl {n : ℕ} {R : Type*} [CommRing R] (A : Fin n → Fin n → R) (x y : Fin n → R) : R :=
  ∑ i, ∑ j, x i * y j * A i j
private lemma q0c {n : ℕ} {R : Type*} [CommRing R] {A : Fin n → Fin n → R}
    (hs : ∀ i j, A j i = -A i j) (x y : Fin n → R) : s5_bl A y x = -s5_bl A x y := by
  rw [s5_bl, s5_bl, sum_comm, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by rw [hs i j]; ring
private lemma x56 {n m : ℕ} {R : Type*} [CommRing R] (A : Fin n → Fin n → R)
    (f : Fin m → R) (g : Fin m → Fin n → R) (y : Fin n → R) :
    s5_bl A (∑ r, f r • g r) y = ∑ r, f r * s5_bl A (g r) y := by
  simp only [s5_bl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
  exact (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).symm
private lemma s5_darb {p s : ℕ} [hp : Fact p.Prime] (hs : 1 ≤ s) :
    let red := ZMod.castHom (dvd_pow_self p (show s ≠ 0 by omega)) (ZMod p)
    ∀ (m : ℕ) (B : Fin (2 * m) → Fin (2 * m) → ZMod (p ^ s)),
      (∀ i, B i i = 0) → (∀ i j, B j i = -B i j) →
      (∀ v : Fin (2 * m) → ZMod p, v ≠ 0 → ∃ j, (∑ i, v i * red (B i j)) ≠ 0) →
      ∃ M : Fin (2 * m) → Fin (2 * m) → ZMod (p ^ s),
        (∀ u : Fin (2 * m) → ZMod p, (∀ j, (∑ i, u i * red (M i j)) = 0) → u = 0) ∧
        ∀ a b : Fin (2 * m), (∑ i, ∑ j, M a i * M b j * B i j) =
          if a.1 / 2 = b.1 / 2 then (if a.1 < b.1 then 1 else if b.1 < a.1 then -1 else 0)
          else 0 := by
  intro red m; induction m with
  | zero => exact fun _ _ _ _ => ⟨Fin.elim0, fun _ _ => funext fun i => i.elim0, fun a => a.elim0⟩
  | succ m ih =>
    intro B halt hskew hnd; let _ : NeZero (p ^ s) := ⟨pow_ne_zero s hp.out.ne_zero⟩
    obtain ⟨k, hk⟩ := hnd (single 0 1) fun h =>
      (@one_ne_zero (ZMod p) _ _) (by
          simpa only [one_ne_zero, Pi.single_eq_same, Pi.zero_apply] using congrFun h 0)
    simp only [single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hk
    let σ := Equiv.swap (1 : Fin (2 * m + 2)) k
    have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one
      (fun h => hk (by rw [← h, halt, map_zero]))
    let B1 (i j : Fin (2 * m + 2)) := B (σ i) (σ j)
    have hsk i j : B1 j i = -B1 i j := hskew _ _
    have hblA x y z : s5_bl B1 (x + y) z = s5_bl B1 x z + s5_bl B1 y z := by
      simp only [s5_bl, Pi.add_apply, add_mul, sum_add_distrib]
    have hblS c x z : s5_bl B1 (c • x) z = c * s5_bl B1 x z := by
      simp only [s5_bl, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
    have hsumR {l} x (f : Fin l → _) (g : Fin l → Fin (2 * m + 2) → _) :
        s5_bl B1 x (∑ r, f r • g r) = ∑ r, f r * s5_bl B1 x (g r) := by
      rw [q0c hsk, x56, ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by rw [← mul_neg, ← q0c hsk]
    let e (j : Fin (2 * m + 2)) : Fin (2 * m + 2) → ZMod (p ^ s) := single j 1
    have hblR x j : s5_bl B1 x (e j) = ∑ i, x i * B1 i j := by simp [s5_bl, e, single_apply]
    have hblE i j : s5_bl B1 (e i) (e j) = B1 i j := by simp [hblR, e, single_apply]
    have halt1 x : s5_bl B1 x x = 0 := by
      conv_lhs => rw [show x = ∑ i, x i • e i from funext fun _ => by simp [e, single_apply]]
      refine sum_induction _ (fun v => s5_bl B1 v v = 0) (fun a b ha hb => by
        rw [hblA, q0c hsk _ a, q0c hsk _ b, hblA, hblA, ha, hb, q0c hsk a b]; ring)
        (by simp only [s5_bl, Pi.zero_apply, zero_mul, Finset.sum_const_zero]) fun i _ => by
          rw [hblS, q0c hsk, hblS, hblE, show B1 i i = 0 from halt _,
            mul_zero, neg_zero, mul_zero]
    have hcop : Nat.Coprime (B1 0 1).val (p ^ s) := (hp.out.coprime_iff_not_dvd.mpr fun hd => hk <|
      by rw [show B 0 k = B1 0 1 by simp [B1, σ, hσ0], ← ZMod.natCast_zmod_val (B1 0 1),
           map_natCast, (ZMod.natCast_eq_zero_iff _ p).mpr hd]).symm.pow_right s
    let u0 := ZMod.unitOfCoprime (B1 0 1).val hcop; let ui : ZMod (p ^ s) := ↑u0⁻¹
    have hbu : B1 0 1 * ui = 1 := by simp [ZMod.coe_unitOfCoprime, u0, ui]
    have hru : red ui ≠ 0 := fun h => (@one_ne_zero (ZMod p) _ _) (by simpa [h] using
      (congrArg red hbu).symm)
    let w (r : Fin (2 * m)) := (-B1 r.succ.succ 1 * ui) • e 0 + (B1 r.succ.succ 0 * ui) • e 1 +
      e r.succ.succ
    have hw0 r : s5_bl B1 (w r) (e 0) = 0 := by
      rw [hblA, hblA, hblS, hblS, hblE, hblE, hblE, hsk 0 1, show B1 0 0 = 0 from halt _]
      linear_combination -B1 r.succ.succ 0 * hbu
    have hw1 r : s5_bl B1 (w r) (e 1) = 0 := by
      rw [hblA, hblA, hblS, hblS, hblE, hblE, hblE, show B1 1 1 = 0 from halt _]
      linear_combination -B1 r.succ.succ 1 * hbu
    have hr21 (r : Fin (2 * m)) : r.succ.succ ≠ 1 := Fin.succ_inj.ne.mpr r.succ_ne_zero
    obtain ⟨M', hM'i, hM'e⟩ := ih (fun a b => s5_bl B1 (w a) (w b)) (fun _ => halt1 _)
      (fun _ _ => q0c hsk _ _) fun c hc => by
        by_contra hno; let u i := ∑ a, c a * red (w a i)
        have hmv j : (∑ i, u i * red (B1 i j)) = ∑ a, c a * red (s5_bl B1 (w a) (e j)) := by
          simp only [u, hblR, sum_mul, mul_sum, map_sum, map_mul, mul_assoc]; exact sum_comm
        have huB : ∀ j, (∑ i, u i * red (B1 i j)) = 0 := Fin.cases (by
            simp only [hmv, hw0, map_zero, mul_zero, Finset.sum_const_zero])
          (Fin.cases (by simp [hmv, hw1]) fun r => by
            have hsp a : s5_bl B1 (w a) (w r) = s5_bl B1 (w a) (e r.succ.succ) := by
              rw [q0c hsk (w r) (w a), hblA, hblA, hblS, hblS, q0c hsk (w a),
                q0c hsk (w a), q0c hsk (w a), hw0, hw1]; simp
            simpa only [hmv, ← hsp] using Classical.not_not.mp fun h => hno ⟨r, h⟩)
        obtain ⟨j, hj⟩ := hnd (u ∘ σ.symm) fun h0 => hc <| funext fun r => by
          simpa [u, w, e, single_apply, hr21 r, Fin.succ_inj] using congrFun h0 (σ r.succ.succ)
        exact hj ((Equiv.sum_comp σ fun i => u (σ.symm i) * red (B i j)).symm.trans
          (by simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, B1] using huB (σ.symm j)))
    let M1 : Fin (2 * m + 2) → Fin (2 * m + 2) → ZMod (p ^ s) :=
      Fin.cases (e 0) (Fin.cases (ui • e 1) fun t => ∑ r, M' t r • w r)
    have h1eq : (Fin.succ 0 : Fin (2 * m + 2)) = 1 := rfl
    refine ⟨fun a j => M1 a (σ.symm j), fun u hu => ?_, fun a b => ?_⟩
    · have hu1 j : (∑ i : Fin (2 * m + 2), u i * red (M1 i j)) = 0 := by
        simpa only [Equiv.symm_apply_apply] using
          (show (∑ i : Fin (2 * m + 2), u i * red (M1 i (σ.symm (σ j)))) = 0 from hu (σ j))
      have hd : ∀ t : Fin (2 * m), u t.succ.succ = 0 := congrFun <| hM'i _ fun r => by
        have h := hu1 r.succ.succ; rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
        dsimp only [M1, Fin.cases_zero, Fin.cases_succ] at h
        simpa [w, e, hr21 r, single_apply, Fin.succ_inj] using h
      have ht1 : u 1 = 0 := (mul_eq_zero.mp <| by
        have h := hu1 1; rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
        dsimp only [M1, Fin.cases_zero, Fin.cases_succ] at h
        simpa [hd, e, h1eq] using h).resolve_right hru
      refine funext (Fin.cases ?_ (Fin.cases ht1 hd))
      have h := hu1 0; rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
      dsimp only [M1, Fin.cases_zero, Fin.cases_succ] at h; simpa [hd, ht1, e, h1eq] using h
    · refine ((Equiv.sum_comp σ fun i => ∑ j, M1 a (σ.symm i) * M1 b (σ.symm j) * B i j).symm.trans
        (sum_congr rfl fun i _ => by simpa [B1] using
          (Equiv.sum_comp σ fun j => M1 a i * M1 b (σ.symm j) * B (σ i) j).symm)).trans ?_
      let J (x y : Fin (2 * m + 2)) : ZMod (p ^ s) :=
        if x.1 / 2 = y.1 / 2 then (if x.1 < y.1 then 1 else if y.1 < x.1 then -1 else 0) else 0
      change s5_bl B1 (M1 a) (M1 b) = J a b
      have hskJ {x y} (h : s5_bl B1 (M1 x) (M1 y) = J x y) : s5_bl B1 (M1 y) (M1 x) = J y x := by
        rw [q0c hsk, h]; dsimp only [J]; split_ifs <;> first | omega | simp
      have hdJ x : s5_bl B1 (M1 x) (M1 x) = J x x := by
        dsimp only [J]; rw [if_pos rfl, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; exact halt1 _
      have h01 : s5_bl B1 (M1 0) (M1 (Fin.succ 0)) = J 0 (Fin.succ 0) := by
        dsimp only [J, M1, Fin.cases_zero, Fin.cases_succ]
        rw [if_pos (by change 0 / 2 = 1 / 2; omega), if_pos (by change 0 < 1; omega), q0c hsk,
          hblS, hblE, hsk 0 1, mul_neg, neg_neg, mul_comm ui, hbu]
      have h20 (t : Fin (2 * m)) : s5_bl B1 (M1 t.succ.succ) (M1 0) = J t.succ.succ 0 := by
        dsimp only [J]; rw [if_neg (by change (t.1 + 2) / 2 ≠ 0 / 2; omega)]
        simp [M1, x56, hw0]
      have h21 (t : Fin (2 * m)) : s5_bl B1 (M1 t.succ.succ) (M1 (Fin.succ 0)) =
          J t.succ.succ (Fin.succ 0) := by
        dsimp only [J, M1, Fin.cases_zero, Fin.cases_succ]
        rw [if_neg (by change (t.1 + 2) / 2 ≠ 1 / 2; omega), q0c hsk, hblS, hsumR]
        simp only [q0c hsk (w _) (e 1), hw1, neg_zero, mul_zero, Finset.sum_const_zero]
      refine Fin.cases (Fin.cases (hdJ 0) (Fin.cases h01 fun t => hskJ (h20 t)) b)
        (Fin.cases (Fin.cases (hskJ h01) (Fin.cases (hdJ _) fun t => hskJ (h21 t)) b)
          fun a' => Fin.cases (h20 a') (Fin.cases (h21 a') fun b' => ?_) b) a
      dsimp only [M1, Fin.cases_succ, J]; rw [x56]
      simp_rw [hsumR, mul_sum, ← mul_assoc]; refine (hM'e a' b').trans ?_
      simp only [Fin.val_succ, show (a'.1 + 1 + 1) / 2 = (b'.1 + 1 + 1) / 2 ↔
        a'.1 / 2 = b'.1 / 2 by omega, Nat.add_lt_add_iff_right]
private lemma s5_tri : ∀ m : ℕ, (m + 1) * m / 2 = m * (m - 1) / 2 + m
  | 0 => rfl
  | r + 1 => by rw [Nat.add_sub_cancel, show (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1)
      by ring, Nat.add_mul_div_left _ _ two_pos]
private lemma x48 {q : ℕ} : Odd q → q ∣ q * (q - 1) / 2 := fun ⟨t, h⟩ =>
  ⟨t, by rw [h, Nat.add_sub_cancel, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]⟩
private lemma x80 {q b : ℕ} (hodd : Odd q) {H : Type*} [Group H] (y : H) {z : H}
    (hz : z ∈ qCentral q H b) :
    groupComm y (z ^ q) * ((groupComm y z) ^ q)⁻¹ ∈ qCentral q H (b + 3) := by
  let c1 := groupComm y z; let c2 := groupComm c1 z; let cz u := q0a q (b + 3) (groupComm u z)
  have hc1 := q34 y hz; have hc2 := gC_L hc1 z
  have hcz1 {u} (hu : u ∈ qCentral q H (b + 2)) : cz u = 1 := q07 (gC_L hu z)
  have hcz {u v} (hu : u ∈ qCentral q H (b + 1)) : cz (u * v) = cz u * cz v := by
    simp only [cz, pr_21, cj_gC, map_mul,
      q07 (gC_L (gC_L hu z) _), mul_one]
  have hpz : ∀ m, cz (c1 ^ m) = q0a q _ c2 ^ m := Nat.rec (by simp [cz, groupComm]) fun _ ih =>
    by rw [pow_succ', hcz hc1, ih, pow_succ']
  have hst : ∀ m, q0a q (b + 3) (groupComm y (z ^ m)) =
      q0a q _ (c1 ^ m * c2 ^ (m * (m - 1) / 2)) := Nat.rec (by simp [groupComm]) fun m ih => by
    have hd0 := qCentral_succ_le _ _ _ (q06.mpr ih)
    have h3 : cz (groupComm y (z ^ m)) = q0a q _ c2 ^ m := by
      rw [← inv_mul_cancel_right (groupComm y (z ^ m)) (c1 ^ m * c2 ^ _),
        hcz (qCentral_succ_le _ _ _ hd0), hcz1 hd0, one_mul, hcz (pow_mem hc1 m), hpz m,
        hcz1 (pow_mem hc2 _), mul_one]
    dsimp only [cz] at h3; change q0a q _ (groupComm y (z ^ (m + 1))) =
      q0a q _ (c1 ^ (m + 1) * c2 ^ ((m + 1) * m / 2))
    rw [pow_succ, q0b, cj_gC, map_mul, map_mul, ih, h3, s5_tri m,
      pow_succ' c1, pow_add c2]; simp only [c1, map_mul, map_pow, mul_assoc]
  exact let ⟨t, ht⟩ := x48 hodd; q06.mpr ((hst q).trans <| by
    rw [map_mul, ht, pow_mul, q07 (pow_mem (q17 hc2) t), mul_one])
private lemma q1c {q : ℕ} (hodd : Odd q) {H : Type*} [Group H] {k : ℕ} (hk : 1 ≤ k)
    {x d : H} (hd : d ∈ qCentral q H k) :
    (x * d) ^ q * (x ^ q * d ^ q * (groupComm d x) ^ (q * (q - 1) / 2))⁻¹ ∈
      qCentral q H (k + 2) := by
  have _ := hodd; have _ := hk; let π := q0a q (k + 2) (H := H); let c := groupComm d x
  have hc r v : π c ^ r * v = v * π c ^ r := (Commute.pow_left (q04 (gC_L hd x) v) r).eq
  have hst : ∀ r, π d ^ r * π x = π x * π d ^ r * π c ^ r := Nat.rec (by
    simp only [Nat.zero_eq,
      pow_zero, one_mul, mul_one]) fun r ih => by
    rw [pow_succ, mul_assoc, show π d * π x = π x * π d * π c by
      simp only [← map_mul]; exact congrArg π (by
          simp only [groupComm, mul_assoc, mul_inv_cancel_left, c]),
      ← mul_assoc, ← mul_assoc, ih, pow_succ (π c)]; simp only [mul_assoc]; congr 2
    rw [← mul_assoc, hc r, mul_assoc]
  have hall : ∀ m, (π x * π d) ^ m = π x ^ m * π d ^ m * π c ^ (m * (m - 1) / 2) :=
    Nat.rec (by simp) fun m ih => by
      let r := m * (m - 1) / 2; change (π x * π d) ^ (m + 1) = _ * π c ^ ((m + 1) * m / 2)
      rw [pow_succ, ih, show π x ^ m * π d ^ m * π c ^ r * (π x * π d) =
        π x ^ m * (π d ^ m * π x) * (π c ^ r * π d) by
          simp only [mul_assoc]; rw [← mul_assoc (π c ^ r), hc]; simp only [mul_assoc],
        hst m, hc r, s5_tri m, pow_succ (π x), pow_succ (π d), pow_add]
      simp only [mul_assoc]
      congr 3; rw [← mul_assoc, hc m, mul_assoc, ← pow_add, add_comm m, pow_add]
  exact q06.mpr (by simpa only [map_mul, map_pow] using hall q)
private lemma x69 {q a : ℕ} (hodd : Odd q) (ha : 1 ≤ a) {H : Type*} [Group H] {x y : H}
    (hxy : x * y⁻¹ ∈ qCentral q H (a + 1)) : x ^ q * (y ^ q)⁻¹ ∈ qCentral q H (a + 2) := by
  obtain ⟨t, ht⟩ := x48 hodd
  have hd : y⁻¹ * x ∈ qCentral q H (a + 1) := by
    simpa only [inv_inv, mul_assoc, inv_mul_cancel,
      mul_one] using Subgroup.Normal.conj_mem inferInstance _ hxy y⁻¹
  have h1 := q06.mp (q1c hodd ha (x := y) (qCentral_succ_le _ _ _ hd))
  rw [mul_inv_cancel_left, map_mul, map_mul, q07 (q17 hd), ht, pow_mul,
    q07 (qCentral_succ_le _ _ _ (pow_mem (q17 (gC_L hd y)) t)), mul_one,
    mul_one] at h1; exact q06.mpr h1
private lemma x02 {q a : ℕ} {H : Type*} [Group H] {x : H} (hx : x ∈ qCentral q H a) :
    ∀ r, x ^ q ^ r ∈ qCentral q H (a + r)
  | 0 => by simpa only [add_zero, pow_zero, pow_one] using hx
  | r + 1 => by rw [pow_succ, pow_mul]; exact q17 (x02 hx r)
private lemma x13 {q : ℕ} {H : Type*} [Group H] (x : H) (r : ℕ) :
    x ^ q ^ r ∈ qCentral q H r := by simpa only [zero_add] using x02 (a := 0) (mem_top x) r
private lemma w1b {q a : ℕ} (hodd : Odd q) (ha : 1 ≤ a) {H : Type*} [Group H] {x y : H}
    (hx : x ∈ qCentral q H a) (hy : y ∈ qCentral q H a) :
    ∀ r, (x * y) ^ q ^ r * (x ^ q ^ r * y ^ q ^ r)⁻¹ ∈ qCentral q H (a + 1 + r)
  | 0 => by simp [one_mem]
  | r + 1 => by
    have h0 := w1b hodd ha hx hy r; rw [show a + 1 + r = a + r + 1 by omega] at h0
    have h1 := x69 hodd (by omega) h0; rw [← pow_mul, ← pow_succ] at h1
    have hm := q06.mp (q1c hodd (by omega) (x := x ^ q ^ r) (x02 hy r))
    rw [map_mul, q07 (pow_mem (x01 (by omega)
      (gC_qC hodd (x02 hy r) (x02 hx r))) _), mul_one] at hm
    exact (by omega : a + r + 2 = a + 1 + (r + 1)) ▸
      q06.mpr ((q06.mp h1).trans (by simpa only [pow_succ, pow_mul] using hm))
private lemma x36 {q b : ℕ} (hodd : Odd q) {H : Type*} [Group H] (x : H) {y : H}
    (hy : y ∈ qCentral q H b) :
    ∀ r, groupComm x y ^ q ^ r * (groupComm x (y ^ q ^ r))⁻¹ ∈ qCentral q H (b + r + 2)
  | 0 => by simp only [add_zero, pow_zero, pow_one, mul_inv_cancel, one_mem]
  | 1 => by simpa only [pow_one, mul_inv_rev, inv_inv] using inv_mem (x80 hodd x hy)
  | r + 2 => by
    have h1 := x69 hodd (by omega) (x36 hodd x hy (r + 1))
    have h2 := x80 hodd x (x02 hy (r + 1))
    rw [← pow_mul, ← pow_succ, show b + (r + 1) + 1 + 2 = b + (r + 2) + 2 by omega] at h1
    rw [← pow_mul, ← pow_succ, show b + (r + 1) + 3 = b + (r + 2) + 2 by omega] at h2
    exact q06.mpr ((q06.mp h1).trans (q06.mp h2).symm)
private def q02 {G : Type*} [One G] [Mul G] {n : ℕ} (f : Fin n → G) : G := (List.ofFn f).prod
private lemma q02z {G : Type*} [One G] [Mul G] (f : Fin 0 → G) : q02 f = 1 := rfl
private lemma fP_1 {G : Type*} [Monoid G] {n : ℕ} :
    q02 (fun _ : Fin n => (1 : G)) = 1 := List.prod_eq_one (by simp)
private lemma m_fP {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) {n : ℕ}
    (f : Fin n → G) : φ (q02 f) = q02 (fun i => φ (f i)) := by
        simp only [q02, map_list_prod, List.map_ofFn, comp_def]
private lemma w06 {G : Type*} [Group G] (S : Subgroup G) {n : ℕ} (f : Fin n → G)
    (h : ∀ i, f i ∈ S) : q02 f ∈ S := S.list_prod_mem (by simp [h])
private lemma fP_cg {G : Type*} [One G] [Mul G] {n : ℕ} {f g : Fin n → G}
    (h : ∀ i, f i = g i) : q02 f = q02 g := congrArg (List.prod ∘ List.ofFn) (funext h)
private lemma fP_mc {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (f g : Fin n → G), (∀ i j, f i * g j = g j * f i) →
      q02 (fun i => f i * g i) = q02 f * q02 g
  | 0, _, _, _ => by simp only [q02z, mul_one]
  | _ + 1, f, g, hc => by
    simp only [q02, List.ofFn_succ, List.prod_cons]
    change f 0 * g 0 * q02 (fun i => (f ∘ Fin.succ) i * (g ∘ Fin.succ) i) =
      f 0 * q02 (f ∘ Fin.succ) * (g 0 * q02 (g ∘ Fin.succ))
    rw [fP_mc (f ∘ Fin.succ) (g ∘ Fin.succ) fun i j => hc i.succ j.succ]
    simp only [mul_assoc]; congr 1; dsimp only [q02]
    rw [← mul_assoc, (Commute.list_prod_right _ (g 0) fun _ hu => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu; exact (hc i.succ 0).symm).eq, mul_assoc]
private lemma fP_sg {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (f : Fin n → G) (i : Fin n), (∀ j, j ≠ i → f j = 1) → q02 f = f i
  | 0, _, i, _ => i.elim0
  | n + 1, f, i, h => by
    revert h; refine Fin.cases (fun h0 => ?_) (fun i0 hs => ?_) i <;>
      simp only [q02, List.ofFn_succ, List.prod_cons]
    · exact (congrArg (f 0 * ·) ((fP_cg fun k : Fin n =>
        h0 k.succ k.succ_ne_zero).trans fP_1)).trans (mul_one _)
    · rw [hs 0 i0.succ_ne_zero.symm, one_mul]
      exact fP_sg (f ∘ Fin.succ) i0 fun k hk => hs k.succ (Fin.succ_inj.ne.mpr hk)
private lemma x92 {g : ℕ} (hg : 2 ≤ g) :
    (fRet2 g).ker = (fRet (2 * g)).ker := by
  let emb : FreeGroup (Fin 2) →* FreeGroup (Fin (2 * g)) := lift fun l => of ⟨l.1, by omega⟩
  have hid := ext_hom ((fRet2 g).comp emb) (MonoidHom.id _) fun l => by
    dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, emb, fRet2]
    rw [lift_apply_of, lift_apply_of, dif_pos l.2]
  have hco := ext_hom (emb.comp (fRet2 g)) (fRet (2 * g)) fun j => by
    simp only [MonoidHom.comp_apply, fRet2, fRet, lift_apply_of]
    split_ifs <;> simp [emb]
  ext u; change fRet2 g u = 1 ↔ fRet (2 * g) u = 1
  rw [← DFunLike.congr_fun hco u]; exact ⟨fun h => by
      simp only [MonoidHom.coe_comp, comp_apply, h, map_one], fun h => by
    simpa only [MonoidHom.id_apply,
      map_one] using (DFunLike.congr_fun hid _).symm.trans (congrArg (fRet2 g) h)⟩
private abbrev s5_RK (q g k : ℕ) : Subgroup (FreeGroup (Fin (2 * g))) :=
  qCentral q _ k ⊓ (fRet2 g).ker
private abbrev s5_NFDom (q g k : ℕ) :=
  (Fin (2 * g - 2) → Multiplicative (ZMod q)) × ({j : Fin (2 * g) // j.1 ≠ 1} → s5_RK q g k)
private def q29 {q g k : ℕ} (hodd : Odd q) (hk : 1 ≤ k) (j : Fin (2 * g)) :
    s5_RK q g k →* FreeGroup (Fin (2 * g)) ⧸ qCentral q _ (k + 2) where
  toFun z := q0a q (k + 2) (groupComm (of j) z.1)
  map_one' := by simp [groupComm]
  map_mul' a b := by
    rw [Subgroup.coe_mul, q0b, cj_gC, map_mul, map_mul, q07
      (x01 (by omega) (gC_qC hodd (q34 _ a.2.1)
        b.2.1)), mul_one, q04 (q34 _ b.2.1)]
private lemma q2b {q g k : ℕ} (hodd : Odd q) (hk : 1 ≤ k) (j : Fin (2 * g))
    (z : s5_RK q g k) (v : FreeGroup (Fin (2 * g)) ⧸ qCentral q _ (k + 2)) :
    q29 hodd hk j z * v = v * q29 hodd hk j z :=
  q04 (q34 _ z.2.1) v
private def w09 {q g k : ℕ} (hodd : Odd q) (hk : 1 ≤ k) :
    s5_NFDom q g k →* FreeGroup (Fin (2 * g)) ⧸ qCentral q _ (k + 2) :=
  have : NeZero q := ⟨hodd.pos.ne'⟩; let W := FreeGroup (Fin (2 * g))
  let P1 (c : Fin (2 * g - 2) → Multiplicative (ZMod q)) := q02 fun i => q0a q (k + 2)
    ((of ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩ : W) ^ ((toAdd (c i)).val * q ^ (k + 1)))
  let P2 (η : {j : Fin (2 * g) // j.1 ≠ 1} → s5_RK q g k) := q02 fun j : Fin (2 * g) =>
    q29 hodd hk j (if h : j.1 ≠ 1 then η ⟨j, h⟩ else 1)
  have hX (i : Fin (2 * g - 2)) n r :
      (of ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩ : W) ^ (n * q ^ r) ∈ qCentral q W r :=
    mul_comm n (q ^ r) ▸ pow_mul (of ⟨i.1 + 2, Nat.add_lt_of_lt_sub i.2⟩ : W) (q ^ r) n ▸
      pow_mem (x13 _ r) n
  { toFun := fun x => P1 x.1 * P2 x.2
    map_one' := by
      have h2 : P2 1 = 1 := (fP_cg fun j => by
        change q29 hodd hk j (if h : j.1 ≠ 1 then
          (1 : {i : Fin (2 * g) // i.1 ≠ 1} → s5_RK q g k) ⟨j, h⟩ else 1) = 1
        split_ifs <;> exact map_one _).trans fP_1
      simp [P1, h2, fP_1]
    map_mul' := fun a b => by
      have h1 : P1 (a.1 * b.1) = P1 a.1 * P1 b.1 := (fP_cg fun i => by
          rw [← map_mul, ← pow_add, ← add_mul, Pi.mul_apply, toAdd_mul, ZMod.val_add]
          conv_rhs => rw [← Nat.div_add_mod ((toAdd (a.1 i)).val + (toAdd (b.1 i)).val) q, add_mul,
            pow_add, map_mul, mul_comm q, mul_assoc, ← pow_succ', q07 (hX i _ (k + 2)),
            one_mul]).trans (fP_mc _ _ fun i _ => q04 (hX i _ _) _)
      have h2 : P2 (a.2 * b.2) = P2 a.2 * P2 b.2 := (fP_cg fun _ => by
          rw [← map_mul]; refine congrArg _ ?_; split_ifs <;> simp).trans
        (fP_mc _ _ fun _ _ => q2b hodd hk _ _ _)
      have hp2 : P2 a.2 * P1 b.1 = P1 b.1 * P2 a.2 := by
        let f (j : Fin (2 * g)) := if h : j.1 ≠ 1 then a.2 ⟨j, h⟩ else 1
        rw [show P2 a.2 = q0a q (k + 2) (q02 fun j => groupComm (of j) (f j).1) from
          (m_fP (q0a q (k + 2)) _).symm]
        exact q04 (w06 _ _ fun j => q34 _ (f j).2.1) _
      simp only [Prod.fst_mul, Prod.snd_mul, h1, h2, mul_assoc]; congr 1
      rw [← mul_assoc, ← hp2, mul_assoc] }
private lemma x7f {q g k : ℕ} (hodd : Odd q) (hk : 1 ≤ k)
    (η : {j : Fin (2 * g) // j.1 ≠ 1} → s5_RK q g k) :
    w09 hodd hk (1, η) =
      q02 fun j => q29 hodd hk j (if h : j.1 ≠ 1 then η ⟨j, h⟩ else 1) := by
  have : NeZero q := ⟨hodd.pos.ne'⟩; simp [w09, fP_1]
private def q37 {q g k : ℕ} (hodd : Odd q) (hg : 2 ≤ g) (hk : 1 ≤ k) :
    s5_RK q g k × s5_NFDom q g k →* FreeGroup (Fin (2 * g)) ⧸ qCentral q _ (k + 2) where
  toFun x := q29 hodd hk ⟨1, by omega⟩ x.1 * w09 hodd hk x.2
  map_one' := by simp only [Prod.fst_one, map_one, Prod.snd_one, mul_one]
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]; congr 1
    rw [← mul_assoc, q2b hodd hk, mul_assoc]
private lemma s5_ker_nf {q g k : ℕ} (hodd : Odd q) (hg : 2 ≤ g) (hk : 1 ≤ k)
    {s : FreeGroup (Fin (2 * g))} (hs : s ∈ (fRet2 g).ker) :
    q0a q (k + 2) (s ^ q ^ (k + 1)) ∈ (w09 hodd hk).range := by
  have : NeZero q := ⟨hodd.pos.ne'⟩; let W := FreeGroup (Fin (2 * g))
  let K := (fRet2 g).ker; let R := (w09 (q := q) (g := g) (k := k) hodd hk).range
  rcases eq_or_ne q 1 with rfl | _
  · have htop : ∀ m, qCentral 1 W m = ⊤ := Nat.rec rfl fun _ ih => top_unique fun x _ => by
      simpa only [pow_one] using q17 (q := 1) (ih.symm ▸ mem_top x)
    exact ⟨1, (map_one _).trans (q07 (htop _ ▸ mem_top _)).symm⟩
  have : Fact (1 < q) := ⟨by have := hodd.pos; omega⟩
  let ab : W →* Multiplicative (Fin (2 * g) → ℤ) := lift fun l => ofAdd (single l 1)
  have hcm_K : ∀ {x : W}, x ∈ K → ∀ y : s5_RK q g k, q0a q (k + 2) (groupComm x y.1) ∈ R :=
    fun {x} hx y => by
      let lhs : W →* W ⧸ qCentral q W (k + 2) :=
        ⟨⟨fun w => q0a q (k + 2) (groupComm w y.1), by simp [groupComm]⟩, fun a b => by
          dsimp only; rw [pr_21, cj_gC, map_mul, map_mul,
            q07 (gC_L (q34 a y.2.1) b), mul_one]⟩
      let rhs : W →* W ⧸ qCentral q W (k + 2) :=
        ⟨⟨fun w => q02 fun j => q29 hodd hk j (y ^ toAdd (ab w) j), by simp [fP_1]⟩,
          fun a b => (fP_cg fun _ => by
            rw [map_mul, toAdd_mul, Pi.add_apply, zpow_add, map_mul]).trans
            (fP_mc _ _ fun _ _ => q2b hodd hk _ _ _)⟩
      have heq := DFunLike.congr_fun (ext_hom lhs rhs fun j0 => by
        change _ = q02 _
        simp_rw [show toAdd (ab (of j0)) = single j0 1 from congrArg toAdd lift_apply_of]
        rw [fP_sg _ j0 fun j hj => by rw [Pi.single_eq_of_ne hj, zpow_zero, map_one],
          Pi.single_eq_same, zpow_one]; rfl) x
      have hx1 : toAdd (ab x) ⟨1, by omega⟩ = 0 := by
        simpa [show fRet2 g x = 1 from hx] using congrArg toAdd (DFunLike.congr_fun (ext_hom
          ((AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom _ ⟨1, by omega⟩)).comp ab)
          ((lift fun l : Fin 2 => ofAdd (if l.1 = 1 then (1 : ℤ) else 0)).comp (fRet2 g))
          fun l => by
            simp only [MonoidHom.comp_apply, ab, fRet2, lift_apply_of]
            by_cases hl : l.1 < 2
            · simp [hl, single_apply, Fin.ext_iff, eq_comm]
            · simp [hl, Fin.ext_iff, show (1 : ℕ) ≠ l.1 by omega]) x)
      refine ⟨(1, fun j => y ^ toAdd (ab x) j.1), (x7f ..).trans <|
        (fP_cg fun j => congrArg _ ?_).trans heq.symm⟩
      split_ifs with hj; · rfl
      rw [show j = ⟨1, by omega⟩ from Fin.ext (Classical.not_not.mp hj), hx1, zpow_zero]
  have hmq {u v : W} (hu : u ∈ qCentral q W 1) (hv : v ∈ qCentral q W 1) :
      q0a q (k + 2) ((u * v) ^ q ^ k) = q0a q _ (u ^ q ^ k) * q0a q _ (v ^ q ^ k) :=
    (q06.mp (by
      simpa only [mul_inv_rev, Nat.reduceAdd,
        add_comm] using w1b hodd le_rfl hu hv k)).trans (map_mul ..)
  let C : Subgroup W :=
    { carrier := {d | d ∈ qCentral q W 1 ∧ q0a q (k + 2) (d ^ q ^ k) ∈ R}
      one_mem' := ⟨one_mem _, by simp [one_mem]⟩
      mul_mem' := fun ⟨h1, r1⟩ ⟨h2, r2⟩ => ⟨mul_mem h1 h2, hmq h1 h2 ▸ mul_mem r1 r2⟩
      inv_mem' := fun ⟨hd, hr⟩ => ⟨inv_mem hd, by rw [inv_pow, map_inv]; exact inv_mem hr⟩ }
  have : C.Normal := ⟨fun d ⟨hd, hr⟩ t => ⟨Subgroup.Normal.conj_mem inferInstance d hd t, by
    rwa [show (t * d * t⁻¹) ^ q ^ k = t * d ^ q ^ k * t⁻¹ from
      (map_pow (MulAut.conj t) d _).symm, map_mul, map_mul, map_inv,
      ← q04 (by simpa only [add_comm] using x02 hd k), mul_inv_cancel_right]⟩⟩
  let HK : Subgroup W :=
    { carrier := {u | u ∈ K ∧ q0a q (k + 2) (u ^ q ^ (k + 1)) ∈ R}
      one_mem' := ⟨one_mem K, by simp [one_mem]⟩
      inv_mem' := fun ⟨hu, hr⟩ => ⟨inv_mem hu, by rw [inv_pow, map_inv]; exact inv_mem hr⟩
      mul_mem' := fun {a b} ⟨ha, ra⟩ ⟨hb, rb⟩ => ⟨mul_mem ha hb, by
        have hcm : Commute (mk' C a) (mk' C b) := mul_inv_eq_one.mp <|
          (eq_one_iff (a * b * (b * a)⁻¹)).mpr <|
          (show a * b * (b * a)⁻¹ = groupComm a⁻¹ b⁻¹ by
            rw [groupComm, inv_inv, inv_inv, mul_inv_rev]; simp only [mul_assoc]) ▸
          ⟨q34 _ trivial, by
            have h := x36 (b := 0) hodd a⁻¹ (mem_top b⁻¹) k; rw [zero_add] at h
            rw [q06.mp h]; exact hcm_K (inv_mem ha) ⟨_, x13 _ k, pow_mem (inv_mem hb) _⟩⟩
        have hd : (a ^ q * b ^ q)⁻¹ * (a * b) ^ q ∈ C := QuotientGroup.eq.mp <| by
          simpa only [← QuotientGroup.mk'_apply, map_mul, map_pow] using (hcm.mul_pow q).symm
        have h1 (z : W) : z ^ q ∈ qCentral q W 1 := q17 trivial
        rw [pow_succ', pow_mul, show (a * b) ^ q = a ^ q * b ^ q * _ from
          (mul_inv_cancel_left (a ^ q * b ^ q) _).symm, hmq (mul_mem (h1 a) (h1 b)) hd.1,
          hmq (h1 a) (h1 b), ← pow_mul, ← pow_mul, ← pow_succ']
        exact mul_mem (mul_mem ra rb) hd.2⟩ }
  let secW : FreeGroup (Fin 2) →* W := lift fun j => of ⟨j.1, by omega⟩
  let H2 := x7e (secW.comp (fRet2 g)) HK fun t u ⟨hu, hr⟩ =>
    ⟨Subgroup.Normal.conj_mem inferInstance _ hu t, by
      rwa [show (t * u * t⁻¹) ^ q ^ (k + 1) = t * u ^ q ^ (k + 1) * t⁻¹ from
        (map_pow (MulAut.conj t) u _).symm, map_mul, map_mul,
      map_inv, ← q04 (x13 _ (k + 1)), mul_inv_cancel_right]⟩
  have hW : s ∈ H2 := induction_on s (one_mem H2) (fun j => by
      change of j * (secW (fRet2 g (of j)))⁻¹ ∈ HK
      dsimp only [fRet2, secW]; rw [lift_apply_of]; by_cases hj : j.1 < 2
      · rw [dif_pos hj, lift_apply_of, mul_inv_cancel]; exact one_mem HK
      · rw [dif_neg hj, map_one, inv_one, mul_one]; let i0 : Fin (2 * g - 2) := ⟨j.1 - 2, by omega⟩
        refine ⟨by change fRet2 g _ = 1; rw [fRet2, lift_apply_of,
            dif_neg hj], ⟨(Pi.mulSingle i0 (ofAdd 1), 1), ?_⟩⟩
        have h2 : ∀ l : Fin (2 * g), q29 hodd hk l (if h : l.1 ≠ 1 then
            (1 : {i : Fin (2 * g) // i.1 ≠ 1} → s5_RK q g k) ⟨l, h⟩ else 1) = 1 :=
          fun _ => by split_ifs <;> exact map_one _
        simp only [w09, MonoidHom.coe_mk, OneHom.coe_mk, h2, fP_1, mul_one]
        refine (fP_sg _ i0 fun i hi => by simp [Pi.mulSingle_eq_of_ne hi]).trans ?_
        simp only [Pi.mulSingle_eq_same, toAdd_ofAdd, ZMod.val_one q, one_mul,
          show (⟨i0.1 + 2, by omega⟩ : Fin _) = j from Fin.ext (by dsimp [i0]; omega)]; rfl)
    (fun _ => inv_mem) (fun _ _ => mul_mem)
  have h := hW.2; change q0a q (k + 2) ((s * (secW (fRet2 g s))⁻¹) ^ _) ∈ R at h
  rwa [show fRet2 g s = 1 from hs, map_one, inv_one, mul_one] at h
private def x55 (q g k d : ℕ) : Subgroup (s5_RK q g k) :=
  Subgroup.closure {z | ∃ (e : ℕ) (_ : e < d) (_ : e ≤ k) (u : FreeGroup (Fin (2 * g)))
    (hu : u ∈ s5_RK q g e), z = ⟨u ^ q ^ (k - e),
      by
        simpa only [Subgroup.coe_toSubmonoid, SetLike.mem_coe,
          show e + (k - e) = k by omega] using x02 hu.1 (k - e), pow_mem hu.2 _⟩}
private lemma x68 {q g k : ℕ} (hodd : Odd q) (hg : 2 ≤ g) (hk : 1 ≤ k) :
    ∀ d ≤ k + 1, ∀ v ∈ s5_RK q g d, ∃ z ∈ x55 q g k d, ∃ x : s5_NFDom q g k,
      q0a q (k + 2) (v ^ q ^ (k + 1 - d)) = q37 hodd hg hk (z, x) := by
  have hK := x92 hg; let Φ := q37 (q := q) (k := k) hodd hg hk
  intro d; induction d with
  | zero =>
    intro _ _ hv; exact let ⟨x, hx⟩ := s5_ker_nf hodd hg hk hv.2
      ⟨1, one_mem _, x, by simpa [Φ, q37] using hx.symm⟩
  | succ d ih =>
    intro hd v hv; rw [Nat.succ_sub_succ]; set r := k - d; let S := x55 q g k (d + 1)
    let P : Subgroup _ :=
      { carrier := {t | t ∈ qCentral q _ (d + 1) ∧ ∃ z ∈ S, ∃ x, q0a q _ (t ^ q ^ r) = Φ (z, x)}
        one_mem' := ⟨one_mem _, 1, one_mem S, 1, by rw [one_pow, map_one]; exact (map_one Φ).symm⟩
        inv_mem' := fun ⟨t, z, s, x, h⟩ =>
          ⟨inv_mem t, z⁻¹, inv_mem s, x⁻¹, by rw [inv_pow, map_inv, h, ← map_inv]; rfl⟩
        mul_mem' := fun ⟨a, z, s, x, h⟩ ⟨b, w, t, y, e⟩ => ⟨mul_mem a b, z * w, mul_mem s t, x * y,
          by
            have hm := w1b hodd (Nat.succ_pos d) a b r
            rw [show d + 1 + 1 + r = k + 2 by omega] at hm
            rw [q06.mp hm, map_mul, h, e, ← map_mul]; rfl⟩ }
    refine (((closure_le P).mpr ?_)
      (s4_qcRel hodd (2 * g) d ⟨hv.1, hK ▸ hv.2⟩)).2
    rintro _ ((⟨u, hu, rfl⟩ | ⟨i, u, hu, rfl⟩) | ht)
    · obtain ⟨z, hz, x, hx⟩ := ih (by omega) u ⟨hu.1, hK.symm ▸ hu.2⟩
      exact ⟨q17 hu.1, z, Subgroup.closure_mono
        (by rintro _ ⟨e, he, hr⟩; exact ⟨e, Nat.lt_succ_of_lt he, hr⟩) hz, x, by
        rwa [← pow_mul, ← pow_succ', show r + 1 = k + 1 - d by omega]⟩
    · have hu' : u ∈ s5_RK q g d := ⟨hu.1, hK.symm ▸ hu.2⟩
      let ur : s5_RK q g k := ⟨u ^ q ^ r,
        by
          simpa only [Subgroup.coe_toSubmonoid, SetLike.mem_coe,
            show d + r = k by omega] using x02 hu.1 r, pow_mem hu'.2 _⟩
      have hgc := x36 hodd (of i) hu.1 r; rw [show d + r + 2 = k + 2 by omega] at hgc
      refine ⟨q34 _ hu.1, ?_⟩; by_cases hi : i.1 = 1
      · refine ⟨ur, subset_closure ⟨d, Nat.lt_succ_self d, by omega, u, hu', rfl⟩, 1,
          (q06.mp hgc).trans ?_⟩
        rw [show i = ⟨1, by omega⟩ from Fin.ext hi]
        simp only [Φ, q37, MonoidHom.coe_mk, OneHom.coe_mk, map_one, mul_one]; rfl
      · refine ⟨1, one_mem S, (1, fun j => if j.1 = i then ur else 1), (q06.mp hgc).trans ?_⟩
        simp only [Φ, q37, MonoidHom.coe_mk, OneHom.coe_mk, map_one, one_mul, x7f]
        refine ((fP_sg _ i fun j hj => ?_).trans
          (by rw [dif_pos hi, if_pos rfl]; rfl)).symm
        by_cases h1 : j.1 ≠ 1
        · rw [dif_pos h1, if_neg hj, map_one]
        · rw [dif_neg h1, map_one]
    · have htr := x02 ht r; rw [show d + 2 + r = k + 2 by omega] at htr
      exact ⟨qCentral_succ_le _ _ _ ht, 1, one_mem S, 1, (q07 htr).trans (map_one Φ).symm⟩
private lemma s5_rNF {q g : ℕ} (hodd : Odd q) (hg : 2 ≤ g) :
    let W := FreeGroup (Fin (2 * g))
    let K := (fRet2 g).ker
    ∀ k : ℕ, 1 ≤ k → ∀ w ∈ qCentral q W (k + 1) ⊓ K,
      ∃ (c : Fin (2 * g - 2) → ℕ) (δ : Fin (2 * g) → W), (∀ j, δ j ∈ qCentral q W k ⊓ K) ∧
        w * ((q02 fun i : Fin (2 * g - 2) =>
            (FreeGroup.of ⟨i.1 + 2, by omega⟩ : W) ^ (c i * q ^ (k + 1))) *
          q02 fun j : Fin (2 * g) => groupComm (FreeGroup.of j) (δ j))⁻¹ ∈
            qCentral q W (k + 2) := by
  intro W K k hk w hw; obtain ⟨z, _, ⟨c, η⟩, heq⟩ := x68 hodd hg hk (k + 1) le_rfl w hw
  rw [Nat.sub_self, pow_zero, pow_one] at heq; let j1 : Fin (2 * g) := ⟨1, by omega⟩
  let δ (j : Fin (2 * g)) : s5_RK q g k := if h : j.1 ≠ 1 then η ⟨j, h⟩ else z
  refine ⟨fun i => (toAdd (c i)).val, fun j => (δ j).1, fun j => (δ j).2,
    q06.mpr (heq.trans ?_)⟩
  simp only [q37, w09, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, m_fP]
  rw [← mul_assoc, q2b hodd hk j1 z, mul_assoc]; congr 1
  have hs := fP_sg (fun j => q29 hodd hk j (if j = j1 then z else 1)) j1
    fun j hj => by simp only [hj, ↓reduceIte, map_one]
  rw [if_pos rfl] at hs; rw [← hs, ← fP_mc _ _ fun _ _ => q2b hodd hk _ _ _]
  refine fP_cg fun j => (map_mul ..).symm.trans (congrArg _ ?_)
  by_cases hj : j.1 ≠ 1
  · simp [δ, hj, show j ≠ j1 from fun e => hj (congrArg Fin.val e)]
  · rw [if_pos (Fin.ext (Classical.not_not.mp hj) : j = j1)]; simp only [δ, dif_neg hj, mul_one]
private lemma x5f {q g : ℕ} (hodd : Odd q) (hg : 2 ≤ g) {k : ℕ} (hk : 1 ≤ k) :
    let W := FreeGroup (Fin (2 * g))
    let K := (fRet2 g).ker
    ∀ d ≤ k, ∀ δ ∈ qCentral q W d ⊓ K, ∃ (u : W) (c : Fin (2 * g - 2) → ℕ) (η : Fin (2 * g) → W),
        u ∈ qCentral q W k ⊓ K ∧ η ⟨1, by omega⟩ = 1 ∧ (∀ j, η j ∈ qCentral q W k ⊓ K) ∧
        (u ^ q * groupComm u (FreeGroup.of ⟨1, by omega⟩)) *
          (groupComm (FreeGroup.of ⟨1, by omega⟩) (δ ^ q ^ (k - d)) *
            (q02 fun i : Fin (2 * g - 2) =>
              (FreeGroup.of ⟨i.1 + 2, by omega⟩ : W) ^ (c i * q ^ (k + 1))) *
            q02 fun j : Fin (2 * g) => groupComm (FreeGroup.of j) (η j))⁻¹ ∈
              qCentral q W (k + 2) := by
  have h1g : 1 < 2 * g := by omega
  intro W K; let j1 : Fin (2 * g) := ⟨1, h1g⟩
  let cm1 := q29 (q := q) (k := k) hodd hk j1; let Φ := q37 (q := q) (k := k) hodd hg hk
  have hca u : q0a q (k + 2) (groupComm u.1 (of j1)) = (cm1 u)⁻¹ := by
    rw [← q08 (of j1), map_inv]; rfl
  let L : s5_RK q g k →* W ⧸ qCentral q W (k + 2) :=
    ⟨⟨fun u => q0a q (k + 2) (u.1 ^ q * groupComm u.1 (of j1)), by simp [groupComm]⟩, fun a b =>
      by
        dsimp only; have hm := w1b hodd hk a.2.1 b.2.1 1; rw [pow_one] at hm
        rw [map_mul, map_mul, map_mul, hca (a * b), hca a, hca b, Subgroup.coe_mul, q06.mp hm,
          map_mul, map_mul, mul_inv_rev]; simp only [mul_assoc]; congr 1
        have hqb := q17 b.2.1
        rw [← mul_assoc, q04 hqb, mul_assoc, q04 hqb, ← mul_assoc,
          (Commute.inv_left (q2b hodd hk j1 b _)).eq, mul_assoc]⟩
  let Sol : Subgroup (s5_RK q g k) :=
    { carrier := {z | ∃ u x, L u = Φ (z, x)}, one_mem' := ⟨1, 1, (map_one L).trans (map_one Φ).symm⟩
      inv_mem' := fun ⟨u, x, h⟩ => ⟨u⁻¹, x⁻¹, by rw [map_inv, h, ← map_inv]; rfl⟩
      mul_mem' := fun ⟨a, x, h⟩ ⟨b, y, k⟩ => ⟨a * b, x * y, by rw [map_mul, h, k, ← map_mul]; rfl⟩ }
  have hSol : ∀ d ≤ k + 1, x55 q g k d ≤ Sol := Nat.rec
    (fun _ => (closure_le Sol).mpr fun _ ⟨_, h, _⟩ => (Nat.not_lt_zero _ h).elim)
    fun d ih hd => (closure_le Sol).mpr fun zr ⟨e, he, hek, v, hv, hzr⟩ =>
      (Nat.lt_succ_iff_lt_or_eq.mp he).elim (fun h => ih (by omega)
        (subset_closure ⟨e, h, hek, v, hv, hzr⟩)) fun he' => by
        subst he'; obtain ⟨z₁, hz₁, x, hzq⟩ := x68 hodd hg hk e (by omega) v hv
        obtain ⟨u₁, x₁, hu₁⟩ := ih (by omega) hz₁; refine ⟨zr⁻¹ * u₁, x⁻¹ * x₁, ?_⟩
        rw [map_mul, show L zr⁻¹ = (Φ (z₁, x))⁻¹ * cm1 zr by
          change q0a q _ _ = _; rw [map_mul, hca zr⁻¹, map_inv, inv_inv, Subgroup.coe_inv,
            inv_pow, map_inv, ← hzq, congrArg Subtype.val hzr, ← pow_mul, ← pow_succ,
            show k - e + 1 = k + 1 - e by omega], hu₁]
        change (cm1 z₁ * _)⁻¹ * cm1 zr * (cm1 z₁ * _) = cm1 zr * _
        have hc w : w * cm1 zr = cm1 zr * w := (q2b hodd hk j1 zr w).symm
        simp only [mul_inv_rev, map_mul, map_inv, mul_assoc]
        rw [← mul_assoc (cm1 z₁)⁻¹, hc, mul_assoc (cm1 zr), inv_mul_cancel_left,
          ← mul_assoc _ (cm1 zr), hc, mul_assoc]
  intro d hd δ hδ; obtain ⟨u, ⟨c, η⟩, he⟩ := hSol (d + 1) (by omega)
    (subset_closure ⟨d, Nat.lt_succ_self d, hd, δ, hδ, rfl⟩)
  let η' (j : Fin (2 * g)) : s5_RK q g k := if h : j.1 ≠ 1 then η ⟨j, h⟩ else 1
  refine ⟨u.1, fun i => (toAdd (c i)).val, fun j => (η' j).1, u.2, by
      simp only [ne_eq, dite_not, ↓reduceDIte, OneMemClass.coe_one, η'],
    fun j => (η' j).2, q06.mpr (he.trans ?_)⟩
  simp only [Φ, q37, w09, q29, η', MonoidHom.coe_mk, OneHom.coe_mk, map_mul,
    m_fP, mul_assoc]; rfl

end ProPDemushkinMain

section ProPDemushkinMain2
private lemma x1f {p n : ℕ} [Fact p.Prime] (f : Fin n → FreeProP p n)
    (h : ∀ l, QuotientGroup.mk (.of l) ∈ Subgroup.closure (Set.range fun j => (f j).1 1)) :
    ∃ φ : FreeProP p n ≃ₜ* _, ∀ j, φ (freeProPGen p n j) = f j :=
  x5c f <| Quotient.ind fun w =>
    FreeGroup.induction_on w (one_mem _) h (fun _ => inv_mem) fun _ _ => mul_mem
private lemma q36 {G : Type*} [Monoid G] {m : ℕ} (f : Fin (m + 1) → G) :
    q02 f = f 0 * q02 (f ·.succ) := by simp only [q02, List.ofFn_succ, List.prod_cons]
private lemma x53 {G : Type*} [Monoid G] : ∀ {m : ℕ} (f : Fin (m + 1) → G),
    q02 f = q02 (f ·.castSucc) * f (.last m)
  | 0, _ => by simp [q02]
  | _ + 1, f => by rw [q36 f, q36 fun i => f i.castSucc,
      x53 fun i => f i.succ, mul_assoc]; rfl
private lemma q1f {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) :
    f (groupComm a b) = groupComm (f a) (f b) := by simp only [groupComm, map_mul, map_inv]
private lemma x88 {G : Type*} [Monoid G] {c : G} (hc : ∀ y, c * y = y * c) (a b d : G) :
    a * c * (b * d) = a * b * (c * d) := by
  rw [mul_assoc a, ← mul_assoc c, hc b, mul_assoc b, ← mul_assoc a]
private lemma x7c {M : Type*} [AddCommMonoid M] {g : ℕ} (hg : 1 ≤ g)
    (f : Fin (2 * g) → M) : ∑ j, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ +
      ∑ k : Fin (2 * (g - 1)), f ⟨k.1 + 2, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (by omega : 2 * (g - 1) + 2 = 2 * g)) f, Fin.sum_univ_succ,
    Fin.sum_univ_succ, ← add_assoc]; rfl
private lemma x47 {G H : Type*} [Group G] [Group H] (f : G →* H) (x : ℕ → G) :
    ∀ {m}, 1 ≤ m → (∀ r, 1 ≤ r → r < m → groupComm (f (x (2 * r))) (f (x (2 * r + 1))) = 1) →
      f (commPairProd m x) = groupComm (f (x 0)) (f (x 1))
  | 0, hm, _ => absurd hm (by omega)
  | 1, _, _ => by simp only [commPairProd, mul_zero, zero_add, one_mul, q1f]
  | m + 2, _, h => by rw [commPairProd, map_mul, x47 f x (by omega) fun r a b =>
      h r a (by omega), q1f, h (m + 1) (by omega) (by omega), mul_one]
private abbrev s6_hz {q : ℕ} (z : ZMod q) : HeisenbergFp q := (0, 0, z)
private lemma x7d {q : ℕ} (x y : ZMod q) : s6_hz x * s6_hz y = s6_hz (x + y) :=
  pr_00 (add_zero 0) (add_zero 0) (by change x + y + 0 * 0 = x + y; ring)
private lemma xa4 {q : ℕ} (hq : Odd q) : qCentral q (HeisenbergFp q) 2 = ⊥ := by
  have h1 : qCentral q (HeisenbergFp q) 1 ≤ heisenbergCenter q := (Subgroup.closure_le _).mpr (by
    rintro _ (⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩)
    · rw [hFp_p _ hq]; exact ⟨rfl, rfl⟩
    · rw [w0a]; exact ⟨rfl, rfl⟩)
  refine eq_bot_iff.mpr ((Subgroup.closure_le _).mpr ?_)
  rintro _ (⟨b, _, rfl⟩ | ⟨_, _, hc, rfl⟩); · exact hFp_p _ hq b
  rw [w0a, (h1 hc).1, (h1 hc).2]
  exact pr_00 rfl rfl (by dsimp only [s6_hz]; change _ = (0 : ZMod q); ring)
private lemma x34 {q r g : ℕ} (hr : Odd r) (hrq : r ∣ q)
    (f : FreeGroup (Fin (2 * g)) →* HeisenbergFp r) : f (demushkinWord q g) = s6_hz (∑ k : Fin g,
      ((f (.of ⟨2 * k.1, by omega⟩)).1 * (f (.of ⟨2 * k.1 + 1, by omega⟩)).2.1 -
        (f (.of ⟨2 * k.1, by omega⟩)).2.1 * (f (.of ⟨2 * k.1 + 1, by omega⟩)).1)) := by
  obtain ⟨c, rfl⟩ := hrq; unfold demushkinWord
  have h0 : f (if h : 0 < 2 * g then .of ⟨0, h⟩ ^ (r * c) else 1) = 1 := by
    split_ifs; exacts [by rw [map_pow, pow_mul, hFp_p _ hr, one_pow], map_one f]
  rw [map_mul, h0, one_mul]
  have hp (m) (hm : m ≤ g) : f (commPairProd m fun i => if h : i < 2 * g then .of ⟨i, h⟩ else 1) =
      s6_hz (∑ k : Fin m, ((f (.of ⟨2 * k.1, by omega⟩)).1 * (f (.of ⟨2 * k.1 + 1, by omega⟩)).2.1 -
        (f (.of ⟨2 * k.1, by omega⟩)).2.1 * (f (.of ⟨2 * k.1 + 1, by omega⟩)).1)) := by
    induction m with
    | zero => exact map_one f
    | succ m im => rw [commPairProd, map_mul, im (by omega), dif_pos (by omega), dif_pos (by omega),
        q1f, w0a, x7d, Fin.sum_univ_castSucc]; rfl
  exact hp g le_rfl
private lemma x33 (p s : ℕ) (H : Type*) [Group H] :
    ∀ k, qCentral p H (s * k) ≤ qCentral (p ^ s) H k
  | 0 => le_rfl
  | k + 1 => by
    let π := QuotientGroup.mk' (qCentral (p ^ s) H (k + 1))
    let A (r : ℕ) : Subgroup (H ⧸ qCentral (p ^ s) H (k + 1)) :=
      { carrier := {x | ∃ y ∈ qCentral (p ^ s) H k, x = π y ^ p ^ r}
        one_mem' := ⟨1, one_mem _, by simp only [map_one, one_pow]⟩
        mul_mem' := fun ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ =>
          ⟨a * b, mul_mem ha hb, by rw [ea, eb, map_mul, Commute.mul_pow (q04 ha _) _]⟩
        inv_mem' := fun ⟨a, ha, ea⟩ => ⟨a⁻¹, inv_mem ha, by rw [ea, map_inv, inv_pow]⟩ }
    have hs r : qCentral p H (s * k + r) ≤ (A r).comap π := by
      induction r with
      | zero => exact (x33 p s H k).trans fun y hy => ⟨y, hy, by
        simp only [pow_zero,
          pow_one]⟩
      | succ r ir =>
        refine (Subgroup.closure_le _).mpr ?_; rintro _ (⟨y, hy, rfl⟩ | ⟨a, b, hb, rfl⟩)
        · obtain ⟨z, hz, e⟩ := ir hy
          exact ⟨z, hz, by change π y ^ p = _; rw [e, ← pow_mul, ← pow_succ]⟩
        · obtain ⟨z, hz, e⟩ := ir hb; change π (groupComm a b) ∈ A (r + 1)
          have h1 : π (groupComm a (z ^ p ^ r)) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr (q34 a (pow_mem hz _))
          rw [q1f, e, ← map_pow, ← q1f, h1]; exact one_mem _
    rw [Nat.mul_succ]; intro x hx; obtain ⟨z, hz, e⟩ := hs s hx; rw [← map_pow] at e
    exact (QuotientGroup.eq_one_iff _).mp
      (e.trans ((QuotientGroup.eq_one_iff _).mpr (q17 hz)))
private noncomputable def q03 (p s n k : ℕ) :
    FreeProP p n →* FreeGroup (Fin n) ⧸ qCentral (p ^ s) (FreeGroup (Fin n)) k :=
  (QuotientGroup.lift _ (QuotientGroup.mk' _) fun _ h =>
    (QuotientGroup.eq_one_iff _).mpr (x33 p s _ k h)).comp (fpPrj p n (s * k))
private lemma pr_17 {p s n k m : ℕ} (hkm : s * k ≤ m) {u : FreeProP p n}
    {w : FreeGroup (Fin n)} (hw : u.1 m = QuotientGroup.mk w) :
    q03 p s n k u = QuotientGroup.mk w := by
  have hl := pr_11 hkm u; rw [hw] at hl
  exact congrArg (QuotientGroup.lift (qCentral p _ (s * k)) (QuotientGroup.mk' _)
    fun _ h => (QuotientGroup.eq_one_iff _).mpr (x33 p s _ k h)) hl.symm
private lemma w1d (p s n k : ℕ) : Continuous (q03 p s n k) :=
  (continuous_of_discreteTopology (α := FreePQuot p n (s * k))).comp (fpP_c p n (s * k))
private lemma x2b {p s n k : ℕ} {u : FreeProP p n} (hu : q03 p s n k u = 1) :
    u ∈ closure (freeProPOf p n '' (qCentral (p ^ s) (FreeGroup (Fin n)) k : Set _)) := by
  rw [mem_closure_iff]; intro U hU huU
  obtain ⟨m, hm⟩ := pr_08
    ((hU.preimage (continuous_id.mul continuous_const)).mem_nhds (by
      simpa only [Set.mem_preimage,
        Pi.mul_apply, id_eq, one_mul] using huU))
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (u.1 (max m (s * k)))
  have hl := pr_11 (le_max_left m (s * k)) (freeProPOf p n w * u⁻¹)
  have h0 : (freeProPOf p n w * u⁻¹).1 (max m (s * k)) = 1 := mul_inv_eq_one.mpr hw
  rw [h0, map_one] at hl; have hu' : freeProPOf p n w * u⁻¹ ∈ (· * u) ⁻¹' U := hm hl.symm
  exact ⟨freeProPOf p n w, by simpa only [Set.mem_preimage, inv_mul_cancel_right] using hu', w,
    (QuotientGroup.eq_one_iff _).mp ((pr_17 (le_max_right _ _) hw.symm).symm.trans hu), rfl⟩
private lemma q2e {p s n m k : ℕ} {F : Type*} [FunLike F (FreeProP p n) (FreeProP p m)]
    [MonoidHomClass F (FreeProP p n) (FreeProP p m)] {φ : F} (hφ : Continuous φ)
    {u : FreeProP p n} (hu : q03 p s n k u = 1) : q03 p s m k (φ u) = 1 := by
  let of := freeProPOf p n
  have hof r v : ∃ z, q03 p s m (r + 1) (φ (of v)) = QuotientGroup.mk z ∧
      (q03 p s m r (φ (of v)) = 1 → z ∈ qCentral (p ^ s) _ r) := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective ((φ (of v)).1 (s * (r + 1)))
    exact ⟨z, pr_17 le_rfl hz.symm, fun h => (QuotientGroup.eq_one_iff _).mp
      ((pr_17 (Nat.mul_le_mul_left s r.le_succ) hz.symm).symm.trans h)⟩
  have hw r : qCentral (p ^ s) _ r ≤
      ((q03 p s m r).comp ((MonoidHomClass.toMonoidHom φ).comp of)).ker := by
    induction r with
    | zero => intro w _; obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective (q03 p s m 0 (φ (of w)))
              exact hz.symm.trans ((QuotientGroup.eq_one_iff _).mpr trivial)
    | succ r ir =>
      refine (Subgroup.closure_le _).mpr ?_; rintro _ (⟨y, hy, rfl⟩ | ⟨a, b, hb, rfl⟩)
      · obtain ⟨z, hz, hm⟩ := hof r y; change q03 p s m (r + 1) (φ (of (y ^ p ^ s))) = 1
        rw [map_pow, map_pow, map_pow, hz, ← QuotientGroup.mk_pow]
        exact (QuotientGroup.eq_one_iff _).mpr (q17 (hm (ir hy)))
      · obtain ⟨za, ha, _⟩ := hof r a; obtain ⟨zb, hb', hm⟩ := hof r b
        change q03 p s m (r + 1) (φ (of (groupComm a b))) = 1
        simp only [groupComm, map_mul, map_inv, ha, hb']
        exact (QuotientGroup.eq_one_iff _).mpr (q34 za (hm (ir hb)))
  exact closure_minimal (by rintro _ ⟨w, h, rfl⟩; exact hw k h)
    (isClosed_singleton.preimage ((w1d p s m k).comp hφ)) (x2b hu)
private lemma x0c {p n k : ℕ} {F : Type*} [FunLike F (FreeProP p n) (FreeProP p n)]
    [MonoidHomClass F (FreeProP p n) (FreeProP p n)] {φ : F} (hφ : Continuous φ)
    {u : FreeProP p n} (hu : u.1 k = 1) : (φ u).1 k = 1 := by
  have h1 (x : FreeProP p n) : q03 p 1 n k x = 1 ↔ x.1 k = 1 := by
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (x.1 k); rw [pr_17 (one_mul k).le hw.symm,
      ← hw, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff, pow_one]
  exact (h1 _).mp (q2e hφ ((h1 _).mpr hu))
private lemma x3c {p s n k j : ℕ} [Fact (p ∣ p ^ s)] (hs : 1 ≤ s) (hjk : j ≤ k)
    {u : FreeProP p n} (hu : q03 p s n k u = 1) : u.1 j = 1 := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (u.1 (s * k))
  have hl := pr_11 (by nlinarith : j ≤ s * k) u; rw [← hw] at hl
  exact hl.symm.trans ((QuotientGroup.eq_one_iff _).mpr (x01 hjk (x31
    Fact.out _ k ((QuotientGroup.eq_one_iff _).mp ((pr_17 le_rfl hw.symm).symm.trans hu)))))
private lemma x99 (p s g : ℕ) :
    q03 p s (2 * g) 1 (freeProPOf p (2 * g) (demushkinWord (p ^ s) g)) = 1 := by
  refine (QuotientGroup.eq_one_iff _).mpr
    (mul_mem (by split_ifs; exacts [q17 trivial, one_mem _]) ?_)
  have hc m : commPairProd m (fun i => if h : i < 2 * g then
      (FreeGroup.of ⟨i, h⟩ : FreeGroup (Fin (2 * g))) else 1) ∈ qCentral (p ^ s) _ 1 := by
    induction m with
    | zero => exact one_mem _
    | succ _ im => exact mul_mem im (q34 _ (k := 0) trivial)
  exact hc g
private noncomputable def q23 {p s n r : ℕ} (hr : Odd r) (hd : r ∣ p ^ s)
    (fn : Fin n → HeisenbergFp r) : FreeProP p n →* HeisenbergFp r :=
  (QuotientGroup.lift _ (FreeGroup.lift fn) fun w hw => by
    have h := x31 hd _ 2 (m_qCl (p ^ s) (FreeGroup.lift fn) 2 ⟨w, hw, rfl⟩)
    rwa [xa4 hr] at h).comp (q03 p s n 2)
private lemma hL_c {p s n r : ℕ} (hr : Odd r) (hd : r ∣ p ^ s)
    (fn : Fin n → HeisenbergFp r) : Continuous (q23 (p := p) hr hd fn) :=
  (continuous_of_discreteTopology (α := FreePQuot (p ^ s) n 2)).comp (w1d p s n 2)
private lemma q05E {p n : ℕ} (s : ℕ) (hodd : Odd p) (R : FreeProP p n) :
    ∃ B : Fin n → Fin n → ZMod (p ^ s), ∀ i j, B i j = (q23 hodd.pow dvd_rfl
      (fun k => (if k = i then 1 else 0, if k = j then 1 else 0, 0)) R).2.2 := ⟨_, fun _ _ => rfl⟩
private noncomputable def q05 {p n : ℕ} (s : ℕ) (hodd : Odd p) (R : FreeProP p n) :
    Fin n → Fin n → ZMod (p ^ s) := (q05E s hodd R).choose
private lemma q05s {p n : ℕ} (s : ℕ) (hodd : Odd p) (R : FreeProP p n) (i j : Fin n) :
    q05 s hodd R i j = (q23 hodd.pow dvd_rfl
      (fun k => (if k = i then 1 else 0, if k = j then 1 else 0, 0)) R).2.2 :=
  (q05E s hodd R).choose_spec i j
private lemma w10 {p s n : ℕ} [hp : Fact p.Prime] (hodd : Odd p) {R : FreeProP p n}
    (hR : q03 p s n 1 R = 1) :
    (∀ i, q05 s hodd R i i = 0) ∧ (∀ i j, q05 s hodd R j i = -q05 s hodd R i j) ∧
    (q05 s hodd R = 0 → ∃ a : Fin n → ℕ, (∀ i, a i < p ^ s) ∧
      q03 p s n 2 R = QuotientGroup.mk (q02 fun i => .of i ^ (a i * p ^ s))) ∧
    ∀ {r}, Odd r → ∀ (hd : r ∣ p ^ s) (f : FreeProP p n →* HeisenbergFp r), Continuous f →
      f R = s6_hz (∑ i, ∑ j, (f (freeProPGen p n i)).1 * (f (freeProPGen p n j)).2.1 *
        ZMod.castHom hd (ZMod r) (q05 s hodd R i j)) := by
  let q := p ^ s; have hq : Odd q := hodd.pow
  let es := (Fintype.equivFin {x : Fin n × Fin n // x.1 < x.2}).symm
  let W := FreeGroup (Fin n); let π2 := QuotientGroup.mk' (qCentral q W 2)
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (R.1 (s * 2))
  have h0 (x : W) : x ∈ qCentral q W 0 := trivial
  have hcm (a b : W) : groupComm a b ∈ qCentral q W 1 := q34 a (h0 b)
  have hqp (a : W) : a ^ q ∈ qCentral q W 1 := q17 (h0 a)
  have hex {z} (hz : z ∈ qCentral q W 1) : π2 z ^ q = 1 :=
    (map_pow π2 z q).symm.trans ((QuotientGroup.eq_one_iff _).mpr (q17 hz))
  let fn (a : Fin n → ℕ) (b : {x : Fin n × Fin n // x.1 < x.2} → ℕ) :=
    (q02 fun i => π2 (.of i ^ q) ^ a i) *
    q02 fun r => π2 (groupComm (.of (es r).1.1) (.of (es r).1.2)) ^ b (es r)
  have hfm (a1 a2 b1 b2) : fn (a1 + a2) (b1 + b2) = fn a1 b1 * fn a2 b2 := by
    simp only [fn, Pi.add_apply, pow_add]
    rw [fP_mc _ _ fun _ _ => Commute.pow_left (q04 (hqp _) _) _,
      fP_mc _ _ fun _ _ => Commute.pow_left (q04 (hcm _ _) _) _]
    refine (x88 (fun y => ?_) _ _ _).symm; simp only [← map_pow, ← m_fP]
    exact q04 (w06 _ _ fun _ => pow_mem (hcm _ _) _) y
  let S : Subgroup (W ⧸ qCentral q W 2) :=
    { carrier := {z | ∃ a b, z = fn a b}, one_mem' := ⟨0, 0, by
        simp only [map_pow, Pi.zero_apply, pow_zero, fP_1, mul_one, fn]⟩
      mul_mem' := fun ⟨a1, b1, e1⟩ ⟨a2, b2, e2⟩ => ⟨a1 + a2, b1 + b2, by rw [e1, e2, hfm]⟩
      inv_mem' := fun ⟨a, b, e⟩ => ⟨(q - 1) • a, (q - 1) • b, e ▸ (eq_inv_of_mul_eq_one_left (by
        have := hq.pos
        have hq1 {ι} (f : ι → ℕ) : (q - 1) • f + f = q • f := funext fun u => by
          change (q - 1) * f u + f u = q * f u; rw [← add_one_mul, (by omega : q - 1 + 1 = q)]
        rw [← hfm, hq1, hq1]; simp only [fn, Pi.smul_apply, smul_eq_mul, pow_mul, hex (hqp _),
          hex (hcm _ _), one_pow, fP_1, mul_one])).symm⟩ }
  have hm (x : {x : Fin n × Fin n // x.1 < x.2}) : π2 (groupComm (.of x.1.1) (.of x.1.2)) ∈ S :=
    ⟨0, fun y => if y = x then 1 else 0, by
      simp only [fn, Pi.zero_apply, pow_zero, fP_1, one_mul]
      rw [fP_sg _ (es.symm x) fun r hr => by
        rw [if_neg fun h => hr (es.symm_apply_eq.mpr h.symm).symm, pow_zero]]; simp⟩
  have hpw (x y : W) : π2 ((x * y) ^ q) = π2 (x ^ q) * π2 (y ^ q) := by
    let c := π2 (groupComm y x)
    have hc r v : c ^ r * v = v * c ^ r := Commute.pow_left (q04 (hcm y x) v) r
    have hsw (r : ℕ) : π2 y ^ r * π2 x = π2 x * π2 y ^ r * c ^ r := by
      induction r with | zero => simp only [pow_zero, one_mul, mul_one] | succ r ir =>
        have hyx : π2 y * π2 x = π2 x * π2 y * c := by simp [c, groupComm, ← mul_assoc]
        rw [pow_succ, mul_assoc, hyx, ← mul_assoc (π2 y ^ r), ← mul_assoc (π2 y ^ r), ir]
        simp only [pow_succ, mul_assoc, hc r]
    have hst (m : ℕ) : (π2 x * π2 y) ^ m = π2 x ^ m * π2 y ^ m * c ^ (m * (m - 1) / 2) := by
      induction m with | zero => simp | succ m im =>
        rw [Nat.add_sub_cancel, s5_tri m, pow_succ, im, mul_assoc _ (c ^ _), hc]
        simp only [mul_assoc, ← mul_assoc (π2 y ^ m) (π2 x), hsw m, pow_succ, pow_add]
        congr 2; rw [← mul_assoc (c ^ m), hc m, mul_assoc, hc]
    obtain ⟨t, ht⟩ := x48 hq; simp only [map_pow, map_mul, hst q, ht, pow_mul, hex (hcm y x),
        one_pow, mul_one, c]
  have hbL (a b c : W) : π2 (groupComm (a * b) c) = π2 (groupComm a c) * π2 (groupComm b c) := by
    rw [pr_21, cj_gC, map_mul, map_mul]
    have h1 : π2 (groupComm (groupComm a c) b) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (gC_L (hcm a c) b)
    rw [h1, mul_one]
  have hbR (a b c : W) : π2 (groupComm a (b * c)) = π2 (groupComm a b) * π2 (groupComm a c) := by
    simp only [← q08 _ a, map_inv, hbL, mul_inv_rev]
    rw [← map_inv, q04 (inv_mem (hcm c a)), map_inv]
  have hi (φ : W →* W ⧸ qCentral q W 2) (h : ∀ i, φ (.of i) ∈ S) (x) : φ x ∈ S :=
    FreeGroup.induction_on (motive := (φ · ∈ S)) x (by rw [map_one]; exact S.one_mem) h
      (fun _ h => by rw [map_inv φ]; exact S.inv_mem h)
      fun _ _ a b => by rw [map_mul]; exact S.mul_mem a b
  have hw1 : w ∈ qCentral q W 1 := (QuotientGroup.eq_one_iff _).mp
    ((pr_17 (Nat.mul_le_mul_left s one_le_two) hw.symm).symm.trans hR)
  obtain ⟨a, b, hc⟩ : π2 w ∈ S := ((Subgroup.closure_le (S.comap π2)).mpr (by
    rintro _ (⟨y, _, rfl⟩ | ⟨x, y, _, rfl⟩)
    · exact hi ⟨⟨fun z => π2 (z ^ q), by simp only [one_pow, map_one]⟩,
      hpw⟩ (fun i0 => ⟨fun i => if i = i0 then 1 else 0,
        0, by
          simp only [fn, Pi.zero_apply, pow_zero, fP_1, mul_one]; rw [fP_sg _
            i0 fun i h => by simp [h]]; simp⟩) y
    · refine hi ⟨⟨fun z => π2 (groupComm z y), by simp [groupComm]⟩, fun a b => hbL a b y⟩ (fun i =>
        hi ⟨⟨fun z => π2 (groupComm (.of i) z), by simp [groupComm]⟩, hbR _⟩ (fun j => ?_) y) x
      rcases lt_trichotomy i j with h | rfl | h
      · exact hm ⟨(i, j), h⟩
      · change π2 (groupComm _ _) ∈ S; simp only [groupComm, inv_mul_cancel_right, inv_mul_cancel,
          map_one, S.one_mem]
      · change π2 (groupComm _ _) ∈ S; rw [← q08, map_inv]
        exact S.inv_mem (hm ⟨(j, i), h⟩))) hw1
  have hR2 : q03 p s n 2 R = π2 ((q02 fun i => .of i ^ (a i * q)) *
      q02 fun r => groupComm (.of (es r).1.1) (.of (es r).1.2) ^ b (es r)) :=
    (pr_17 le_rfl hw.symm).trans
      (hc.trans (by simp only [fn, ← map_pow, ← pow_mul, mul_comm q, ← m_fP, ← map_mul]))
  let B (i j : Fin n) : ZMod (p ^ s) :=
    if h : i < j then b ⟨(i, j), h⟩ else if h' : j < i then -(b ⟨(j, i), h'⟩) else 0
  have hev {r} (hr : Odd r) (hd : r ∣ p ^ s) (f : FreeProP p n →* HeisenbergFp r)
      (hf : Continuous f) : f R = s6_hz (∑ i, ∑ j, (f (freeProPGen p n i)).1 *
        (f (freeProPGen p n j)).2.1 * ZMod.castHom hd (ZMod r) (B i j)) := by
    have hcf {m} (z : Fin m → ZMod r) : (q02 fun k => s6_hz (z k)) = s6_hz (∑ k, z k) := by
      induction m with
      | zero => rfl
      | succ _ im => rw [q36, im, x7d, Fin.sum_univ_succ]
    let fn k := f (freeProPGen p n k); let g0 := FreeGroup.lift fn
    have hg k : g0 (.of k) = fn k := FreeGroup.lift_apply_of
    rw [DFunLike.congr_fun (fpExt (φ := f) (ψ := q23 hr hd fn) hf
      (hL_c hr hd fn) fun _ => FreeGroup.lift_apply_of.symm) R]
    dsimp only [q23, MonoidHom.comp_apply]; rw [hR2]; obtain ⟨m, hm⟩ := hd; change g0 _ = _
    let t i j : ZMod r := if h : i < j then b ⟨(i, j), h⟩ * ((fn i).1 * (fn j).2.1) else 0
    let u i j : ZMod r := if h : i < j then b ⟨(i, j), h⟩ * ((fn i).2.1 * (fn j).1) else 0
    let fz (q : Fin n × Fin n) := t q.1 q.2 - u q.1 q.2
    rw [map_mul, m_fP, (fP_cg fun i => by rw [map_pow, congrArg (a i * ·) hm,
        ← mul_assoc, mul_comm (a i), mul_assoc, pow_mul, hFp_p _ hr, one_pow]).trans
        fP_1, one_mul, m_fP, (fP_cg fun k => by
        rw [map_pow, q1f, hg, hg, pr_01 _, w0a]
        exact pr_00 (by change _ * 0 = 0; simp) (by change _ * 0 = 0; simp) (by
          dsimp only [s6_hz, fz, t, u]; rw [dif_pos (es k).2, dif_pos (es k).2]; ring)).trans
        (hcf fun k => fz (es k))]
    refine pr_00 rfl rfl ?_; dsimp only [s6_hz]
    rw [Equiv.sum_comp es fun x => fz x, (Finset.sum_subtype (Finset.univ.filter
        fun q : Fin n × Fin n => q.1 < q.2) (fun _ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fz).symm,
      Finset.sum_subset (Finset.subset_univ _) fun q _ h => by
        have hn : ¬q.1 < q.2 := fun h' => h (by
            simp only [Finset.mem_filter, Finset.mem_univ, h', and_self])
        simp only [fz, t, u, dif_neg hn, sub_self], Fintype.sum_prod_type]
    simp only [fz, Finset.sum_sub_distrib]; rw [Finset.sum_comm (f := u)]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [t, u, B, fn]; rcases lt_trichotomy i j with h | rfl | h
    · rw [dif_pos h, dif_neg (lt_asymm h), dif_pos h, map_natCast]; ring
    · simp only [lt_irrefl, ↓reduceDIte, sub_self, map_zero, mul_zero]
    · rw [dif_neg (lt_asymm h), dif_pos h, dif_neg (lt_asymm h), dif_pos h, map_neg, map_natCast]
      ring
  have hB : q05 s hodd R = B := funext fun i => funext fun j => by
    let fn (k : Fin n) : HeisenbergFp (p ^ s) := (if k = i then 1 else 0, if k = j then 1 else 0, 0)
    have hg k : q23 (p := p) hq dvd_rfl fn (freeProPGen p n k) = fn k :=
      FreeGroup.lift_apply_of
    simpa [q05s, s6_hz, fn, hg, ZMod.castHom_self] using
      congrArg (·.2.2) (hev hq dvd_rfl _ (hL_c (p := p) hq dvd_rfl fn))
  rw [hB]; refine ⟨fun i => by simp only [B, lt_irrefl, ↓reduceDIte], fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [lt_asymm h, ↓reduceDIte, h, B]
    · simp only [B, lt_irrefl, ↓reduceDIte, neg_zero]
    · simp only [h, ↓reduceDIte, lt_asymm h, neg_neg, B],
      fun h0' => ⟨fun i => a i % q,
      fun _ => Nat.mod_lt _ (pow_pos hp.out.pos s), hR2.trans ?_⟩, hev⟩
  have hx {u} (hu : u ∈ qCentral q W 1) (m) : π2 (u ^ (q * m)) = 1 := by
    rw [pow_mul, map_pow, map_pow, hex hu, one_pow]
  change π2 _ = π2 _; simp only [map_mul, m_fP]
  refine (mul_eq_left.mpr ((fP_cg fun k => ?_).trans fP_1)).trans
    (fP_cg fun i => ?_)
  · obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp
      (by simpa [B, (es k).2] using congrFun (congrFun h0' (es k).1.1) (es k).1.2)
    rw [ht]; exact hx (hcm _ _) t
  · have h2 : π2 (.of i ^ (q * (a i / q) * q)) = 1 := by
      rw [mul_comm _ q, pow_mul]; exact hx (hqp _) _
    conv_lhs => rw [← Nat.mod_add_div (a i) q, add_mul, pow_add, map_mul, h2, mul_one]
private lemma s6_chiE (p q g : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    ∃ χ : FreeProP p (2 * g) →* OnePlusQ p q,
      χ = (dualizingChar p q g).comp (demushkinMk p q g) := ⟨_, rfl⟩
private noncomputable def x00 (p q g : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    FreeProP p (2 * g) →* OnePlusQ p q := (s6_chiE p q g).choose
private lemma x4b (p q g : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    x00 p q g = (dualizingChar p q g).comp (demushkinMk p q g) := (s6_chiE p q g).choose_spec
private lemma q19 (p q g : ℕ) [Fact p.Prime] [Fact (p ∣ q)] : Continuous (x00 p q g) :=
  (x4b p q g).symm ▸ (dCh_c p q g).comp (dMk_c p q g)
private lemma q2a {p q g : ℕ} [Fact p.Prime] [Fact (p ∣ q)] (u : FreeProP p (2 * g)) :
    x00 p q g u = x00 p q 1 (fpRet p g u) :=
  DFunLike.congr_fun (fpExt (φ := x00 p q g)
    (ψ := (x00 p q 1).comp (fpRet p g)) (q19 p q g)
    ((q19 p q 1).comp (fpL_c _)) fun j => by
    change x00 p q g _ = x00 p q 1 (fpLft _ _)
    rw [x4b, x4b]
    change dualizingChar p q g (demushkinGen p q g j) = _
    rw [dCh_g, fpL_g]; by_cases hj : j.1 < 2
    · rw [dif_pos hj]; exact (dCh_g p q 1 ⟨j.1, hj⟩).symm
    · rw [dif_neg hj, if_neg (by omega), map_one]) u
private lemma x3e {p s n : ℕ} [Fact p.Prime] [Fact (p ∣ p ^ s)]
    {χ : FreeProP p n →* OnePlusQ p (p ^ s)} (hχ : Continuous χ) (k : ℕ) (j : Fin n)
    {u : FreeProP p n} (hu : q03 p s n k u = 1) : ((p ^ s : ℕ) : ℤ_[p]) ^ k ∣ q01 χ j u :=
  closure_minimal (t := {v | ((p ^ s : ℕ) : ℤ_[p]) ^ k ∣ q01 χ j v})
    (by rintro _ ⟨w, hw, rfl⟩; exact x12 hχ j k hw)
    (by simp_rw [Nat.cast_pow, ← pow_mul, q13]
        exact isClosed_le (continuous_norm.comp (fD_pr χ hχ j).1) continuous_const)
    (x2b hu)
private lemma x54 {p q g : ℕ} [Fact p.Prime] [Fact (p ∣ q)] (hg : 1 ≤ g)
    (j : Fin (2 * g)) : q01 (x00 p q g) j (freeProPOf p (2 * g) (demushkinWord q g)) = 0 :=
  (x27 hg (q19 p q g)).mpr (fun i => by rw [x4b]; exact dCh_g p q g i) j
private lemma x35 {p q g : ℕ} [Fact p.Prime] [Fact (p ∣ q)]
    {α : FreeProP p (2 * g) ≃ₜ* FreeProP p (2 * g)}
    (hα : ∀ u, fpRet p g (α u) = fpRet p g u) {u : FreeProP p (2 * g)}
    (hu : ∀ i, q01 (x00 p q g) i u = 0) (j : Fin (2 * g)) :
    q01 (x00 p q g) j (α.symm u) = 0 := by
  have hc : (x00 p q g).comp α.symm.toMulEquiv.toMonoidHom = x00 p q g := MonoidHom.ext
    fun x => by change x00 _ _ _ (α.symm x) = _; rw [q2a (α.symm x), ← hα,
      α.apply_symm_apply, ← q2a]
  change q01 _ j (α.symm.toMulEquiv.toMonoidHom u) = 0
  rw [q26 (q19 p q g) α.symm.continuous j u, hc]; simp [hu]
private lemma x3d {p m n : ℕ} [Fact p.Prime] (h : (p : ℤ_[p]) ^ m ∣ (n : ℤ_[p])) :
    p ^ m ∣ n := Int.natCast_dvd_natCast.mp (PadicInt.norm_int_le_pow_iff_dvd.mp
  (by simpa only [Int.cast_natCast, zpow_neg, zpow_natCast] using (q13 p m n).mp h))
private lemma x52 (p q : ℕ) {g : ℕ} (hg : 1 ≤ g) :
    fpRet p g (freeProPOf p (2 * g) (demushkinWord q g)) =
      freeProPOf p 2 (demushkinWord q 1) := by
  rw [pr_18]; congr 1; unfold demushkinWord
  rw [map_mul, x47 _ _ hg fun r _ _ => by
    simp only [dif_pos (by omega : 2 * r < 2 * g),
      dif_pos (by omega : 2 * r + 1 < 2 * g), fRet2, FreeGroup.lift_apply_of,
      dif_neg (by omega : ¬2 * r < 2), dif_neg (by omega : ¬2 * r + 1 < 2), groupComm, inv_one,
      mul_one]]
  simp [commPairProd, fRet2, (by omega : 0 < 2 * g), (by omega : 1 < 2 * g)]
private lemma s6_darbNd {p s g : ℕ} [hp : Fact p.Prime] (hs : 1 ≤ s) (hg : 2 ≤ g) (hodd : Odd p)
    (ψ : FreeProP p (2 * g) ≃ₜ* FreeProP p (2 * g)) {R1 : FreeProP p (2 * g)}
    (h0m : ψ (freeProPOf p (2 * g) (demushkinWord (p ^ s) g)) ∈
      (Subgroup.normalClosure ({R1} : Set _)).topologicalClosure)
    (hBe : ∀ {r} (_ : Odd r) (hd : r ∣ p ^ s) (φ : FreeProP p (2 * g) →* HeisenbergFp r),
      Continuous φ → φ R1 = s6_hz (∑ i, ∑ j, (φ (freeProPGen p (2 * g) i)).1 *
        (φ (freeProPGen p (2 * g) j)).2.1 * ZMod.castHom hd (ZMod r) (q05 s hodd R1 i j)))
    (rv : Fin (2 * (g - 1)) → Fin (2 * g) → ZMod (p ^ s))
    (hri : ∀ a b, rv a ⟨b.1 + 2, by omega⟩ = if a = b then 1 else 0)
    (hrlo : ∀ (a) {u : Fin (2 * g)}, ¬2 ≤ u.1 → (∑ k, rv a k * q05 s hodd R1 k u) = 0)
    (v0 : Fin (2 * (g - 1)) → ZMod p) (hv0 : v0 ≠ 0) :
    let red := ZMod.castHom (dvd_pow_self p (by omega : s ≠ 0)) (ZMod p)
    ∃ b : Fin (2 * (g - 1)),
      (∑ a, v0 a * red (∑ k, rv a k * q05 s hodd R1 k ⟨b.1 + 2, by omega⟩)) ≠ 0 := by
  intro red; by_contra hall; let dp : p ∣ p ^ s := dvd_pow_self p (by omega)
  let gen := freeProPGen p (2 * g)
  let ix (k : Fin (2 * (g - 1))) : Fin (2 * g) := ⟨k.1 + 2, by omega⟩
  let v k := ∑ a, v0 a * red (rv a k)
  have hv j : (∑ i, v i * red (q05 s hodd R1 i j)) = 0 := by
    simp only [v, Finset.sum_mul]; rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ← map_mul, ← map_sum]; by_cases hj : 2 ≤ j.1
    · rw [(Fin.ext (by dsimp only [ix]; omega) : j = ix ⟨j.1 - 2, by omega⟩)]
      exact Classical.not_not.mp fun h => hall ⟨_, h⟩
    · simp only [hrlo _ hj, map_zero, mul_zero, Finset.sum_const_zero]
  let ab (u : Fin (2 * g) → ZMod p) := q23 (p := p) hodd dp fun k => (u k, 0, 0)
  have habg u k : (ab u (gen k)).1 = u k :=
    congrArg Prod.fst (show ab u (gen k) = (u k, 0, 0) from FreeGroup.lift_apply_of)
  let _ : TopologicalSpace (Multiplicative (ZMod p)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod p)) := ⟨rfl⟩
  let p1 : HeisenbergFp p →* Multiplicative (ZMod p) := ⟨⟨fun h => .ofAdd h.1, rfl⟩, fun _ _ => rfl⟩
  let p2 : HeisenbergFp p →* Multiplicative (ZMod p) :=
    ⟨⟨fun h => .ofAdd h.2.1, rfl⟩, fun _ _ => rfl⟩
  have hext (a1 a2 : HeisenbergFp p →* Multiplicative (ZMod p))
      {f1 f2 : FreeProP p (2 * g) →* HeisenbergFp p} (c1 : Continuous f1) (c2 : Continuous f2)
      (hg : ∀ k, Multiplicative.toAdd (a1 (f1 (gen k))) =
        Multiplicative.toAdd (a2 (f2 (gen k)))) (x) :
      Multiplicative.toAdd (a1 (f1 x)) = Multiplicative.toAdd (a2 (f2 x)) :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun (fpExt
      (φ := a1.comp f1) (ψ := a2.comp f2) ((continuous_of_discreteTopology (f := a1)).comp c1)
      ((continuous_of_discreteTopology (f := a2)).comp c2)
      fun k => Multiplicative.toAdd.injective (hg k)) x)
  obtain ⟨k0, hk0'⟩ : ∃ k, (ab v (ψ (gen k))).1 ≠ 0 := by
    by_contra h0; refine hv0 (funext fun b => ?_)
    have h1 := (habg v (ix b)).symm.trans ((congrArg (fun x => (ab v x).1)
      (ψ.apply_symm_apply _).symm).trans (hext p1 p1
        (f1 := (ab v).comp ψ.toMulEquiv.toMonoidHom)
        ((hL_c hodd dp _).comp ψ.continuous) (f2 := 1) continuous_const
        (fun k => Classical.not_not.mp fun hk => h0 ⟨k, hk⟩) (ψ.symm (gen (ix b)))))
    simpa [v, ix, hri, apply_ite red] using h1
  let m0 := 2 * (k0.1 / 2) + (1 - k0.1 % 2)
  let fm (l : Fin (2 * g)) : ZMod p := if l.1 = m0 then 1 else 0
  let fw := q23 (p := p) hodd dp fun j => (v j, (ab fm (ψ.symm (gen j))).1, 0)
  have hfc : Continuous fw := hL_c hodd dp _
  have hfg j : fw (gen j) = (v j, (ab fm (ψ.symm (gen j))).1, 0) := FreeGroup.lift_apply_of
  have hk0 : fw (ψ (freeProPOf p (2 * g) (demushkinWord (p ^ s) g))) = 1 :=
    closure_minimal (t := (fw.ker : Set _)) (Subgroup.normalClosure_le_normal (by
      rintro _ rfl; refine (hBe hodd dp fw hfc).trans (pr_00 rfl rfl ?_)
      change (∑ i, ∑ j, (fw (gen i)).1 * (fw (gen j)).2.1 * _) = 0; simp only [hfg]
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ => by
        simpa only [Finset.mul_sum, mul_left_comm, ← mul_assoc, mul_zero] using
          congrArg ((ab fm (ψ.symm (gen j))).1 * ·) (hv j)))
    (isClosed_singleton.preimage hfc) h0m
  have hfx k : (fw (ψ (gen k))).1 = (ab v (ψ (gen k))).1 :=
    hext p1 p1 hfc (hL_c hodd dp _) (fun j => (congrArg (·.1) (hfg j)).trans (habg v j).symm) _
  have hfy k : (fw (ψ (gen k))).2.1 = fm k := (hext p2 p1 hfc (f2 := (ab fm).comp
    ψ.symm.toMulEquiv.toMonoidHom) ((hL_c hodd dp _).comp ψ.symm.continuous)
    (fun j => congrArg (·.2.1) (hfg j)) _).trans
      (by change (ab fm (ψ.symm (ψ _))).1 = _; rw [ψ.symm_apply_apply, habg])
  have hz := congrArg (·.2.2) (hk0.symm.trans
    (x34 hodd dp ((fw.comp ψ.toMulEquiv.toMonoidHom).comp (freeProPOf p (2 * g)))))
  change (0 : ZMod p) = ∑ r : Fin g, ((fw (ψ (gen _))).1 * (fw (ψ (gen _))).2.1 -
    (fw (ψ (gen _))).2.1 * (fw (ψ (gen _))).1) at hz
  simp only [hfx, hfy, fm] at hz
  rw [Finset.sum_eq_single ⟨k0.1 / 2, by omega⟩ (fun r _ hr => by
    have : r.1 ≠ k0.1 / 2 := Fin.val_ne_of_ne hr; dsimp only [m0]
    rw [if_neg (by omega), if_neg (by omega), mul_zero, zero_mul, sub_zero])
    fun h => (h (Finset.mem_univ _)).elim] at hz
  dsimp only at hz; by_cases he : k0.1 % 2 = 0
  · rw [if_pos (by omega), if_neg (by omega), mul_one, zero_mul, sub_zero,
      (Fin.ext (by dsimp; omega) : (⟨2 * (k0.1 / 2), by omega⟩ : Fin _) = k0)] at hz
    exact hk0' hz.symm
  · rw [if_neg (by omega), if_pos (by omega), mul_zero, one_mul, zero_sub,
      (Fin.ext (by dsimp; omega) : (⟨2 * (k0.1 / 2) + 1, by omega⟩ : Fin _) = k0)] at hz
    exact hk0' (neg_eq_zero.mp hz.symm)
private lemma s6_foxZ {p s g : ℕ} [hp : Fact p.Prime] (hg : 2 ≤ g) (hodd : Odd p)
    [Fact (p ∣ p ^ s)] {R1 : FreeProP p (2 * g)}
    (hR1r : fpRet p g R1 = freeProPOf p 2 (demushkinWord (p ^ s) 1))
    (hDR1 : ∀ j, q01 (x00 p (p ^ s) g) j R1 = 0)
    {ψ1 : FreeProP p (2 * g) ≃ₜ* FreeProP p (2 * g)} (hψ1r : ∀ u, fpRet p g (ψ1 u) = fpRet p g u)
    {a : Fin (2 * g) → ℕ} (hlt : ∀ j, a j < p ^ s)
    (hD2 : q03 p s (2 * g) 2
        (ψ1.symm R1 * (freeProPOf p (2 * g) (demushkinWord (p ^ s) g))⁻¹) =
      q03 p s (2 * g) 2 (freeProPOf p (2 * g) (q02 fun i => .of i ^ (a i * p ^ s))))
    (j : Fin (2 * g)) : a j = 0 := by
  let q := p ^ s; have hq : Odd q := hodd.pow
  let gen := freeProPGen p (2 * g); let of := freeProPOf p (2 * g)
  let D := ψ1.symm R1 * (of (demushkinWord q g))⁻¹
  let χ := x00 p q g; have hχc := q19 p q g
  have hd0 := x3e hχc 2 j (u := D⁻¹ * of (q02 fun i => .of i ^ (a i * q)))
    (by rw [map_mul, map_inv, hD2]; exact inv_mul_cancel _)
  obtain ⟨_, hD1', hDg, hm⟩ := fD_pr χ hχc j
  have hχD : χ D⁻¹ = 1 := by
    rw [map_inv, map_mul, map_inv, q2a (ψ1.symm R1), q2a (of _), ← hψ1r,
      ψ1.apply_symm_apply, hR1r, x52 p q (by omega), mul_inv_cancel, inv_one]
  rw [hm, q2f hχc, hm, x35 hψ1r hDR1 j, q2f hχc,
    x54 (by omega) j, hχD] at hd0
  change (q : ℤ_[p]) ^ 2 ∣ _ * (0 + _ * (_ * 0)) + 1 * _ at hd0
  simp only [mul_zero, add_zero, zero_add, one_mul] at hd0; obtain ⟨z, hz⟩ := (χ (gen j)).2
  have ht (r : ℕ) : (q : ℤ_[p]) ^ 2 ∣ (1 + q * z) ^ r - 1 - r * (q * z) := by
    induction r with
    | zero => rw [pow_zero, sub_self, Nat.cast_zero, zero_mul, sub_zero]; exact dvd_zero _
    | succ r ir =>
      convert dvd_add (dvd_mul_of_dvd_left ir (1 + q * z))
        (dvd_mul_right ((q : ℤ_[p]) ^ 2) (r * z ^ 2)) using 1; push_cast; ring
  obtain ⟨v, hv⟩ : q ∣ ∑ r ∈ Finset.range (a j * q), r :=
    hq.coprime_two_left.symm.dvd_of_dvd_mul_right
      (Finset.sum_range_id_mul_two _ ▸ dvd_mul_of_dvd_left (dvd_mul_left q _) _)
  have hj : (q : ℤ_[p]) ^ 2 ∣ q01 χ j (gen j ^ (a j * q)) - (a j * q : ℕ) := by
    rw [q1b hχc, hDg, if_pos rfl, mul_one, eq_add_of_sub_eq' hz]
    convert dvd_add (Finset.dvd_sum fun r (_ : r ∈ Finset.range (a j * q)) => ht r)
      ⟨z * v, show (∑ r ∈ Finset.range (a j * q), (r : ℤ_[p])) * (q * z) = _ by
        rw [← Nat.cast_sum, hv, Nat.cast_mul]; ring⟩
      using 1; simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, sub_add_cancel]
  have hpr {m} (f : Fin m → Fin (2 * g)) : (q : ℤ_[p]) ^ 2 ∣
      q01 χ j (of (q02 fun r => .of (f r) ^ (a (f r) * q))) -
        ∑ r, if f r = j then ((a j * q : ℕ) : ℤ_[p]) else 0 := by
    induction m with
    | zero => simp only [q02z, map_one, hD1',
        Fintype.sum_empty, sub_zero]; exact dvd_zero _
    | succ m im =>
      rw [q36, map_mul, hm, Fin.sum_univ_succ, map_pow]; have hi := im fun r => f r.succ
      let tj (k : Fin (2 * g)) : ℤ_[p] := if k = j then ((a j * q : ℕ) : ℤ_[p]) else 0
      have hd : (q : ℤ_[p]) ∣
          q01 χ j (of (q02 fun r => .of (f r.succ) ^ (a (f r.succ) * q))) := by
        have hs : (q : ℤ_[p]) ∣ ∑ r : Fin m, tj (f r.succ) := Finset.dvd_sum fun r _ => by
          dsimp only [tj]; split_ifs; exacts [⟨a j, by rw [Nat.cast_mul, mul_comm]⟩, dvd_zero _]
        have h1 := dvd_add ((dvd_pow_self (q : ℤ_[p]) two_ne_zero).trans hi) hs
        change (q : ℤ_[p]) ∣ _ - ∑ r : Fin m, tj (f r.succ) + _ at h1; rwa [sub_add_cancel] at h1
      have h0 : (q : ℤ_[p]) ^ 2 ∣ q01 χ j (gen (f 0) ^ (a (f 0) * q)) - tj (f 0) := by
        dsimp only [tj]; split_ifs with e
        exacts [e ▸ hj,
          by rw [q1b hχc, hDg, if_neg e, mul_zero, sub_zero]; exact dvd_zero _]
      convert dvd_add (dvd_add h0
        ((sq (q : ℤ_[p])).symm ▸ mul_dvd_mul (χ (gen (f 0) ^ (a (f 0) * q))).2 hd)) hi using 1
      dsimp only [tj]
      change q01 χ j (gen (f 0) ^ _) + (χ (gen (f 0) ^ _)).1 * _ - _ = _; ring
  have hfp := dvd_sub hd0 (hpr fun r => r)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_sub_cancel, q, Nat.cast_pow,
    ← pow_mul] at hfp; obtain ⟨m, hm'⟩ := x3d hfp
  exact Nat.eq_zero_of_dvd_of_lt ⟨m, Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos s)
    (by rw [hm', mul_two, pow_add, mul_right_comm])⟩ (hlt j)
private lemma x61 {p s g : ℕ} [hp : Fact p.Prime] (hs : 1 ≤ s) (hg : 2 ≤ g)
    (hodd : Odd p) [Fact (p ∣ p ^ s)] (ψ : FreeProP p (2 * g) ≃ₜ* FreeProP p (2 * g))
    {R1 : FreeProP p (2 * g)} (hR1 : q03 p s (2 * g) 1 R1 = 1)
    (h0m : ψ (freeProPOf p (2 * g) (demushkinWord (p ^ s) g)) ∈
      (Subgroup.normalClosure ({R1} : Set _)).topologicalClosure)
    (hR1r : fpRet p g R1 = freeProPOf p 2 (demushkinWord (p ^ s) 1))
    (hDR1 : ∀ j, q01 (x00 p (p ^ s) g) j R1 = 0) :
    ∃ ψ1 : FreeProP p (2 * g) ≃ₜ* FreeProP p (2 * g),
      (∀ u, fpRet p g (ψ1 u) = fpRet p g u) ∧ q03 p s (2 * g) 2
        (ψ1.symm R1 * (freeProPOf p (2 * g) (demushkinWord (p ^ s) g))⁻¹) = 1 := by
  have h0g : 0 < 2 * g := by omega
  have h1g : 1 < 2 * g := by omega
  let q := p ^ s; have hq : Odd (p ^ s) := hodd.pow; have _ : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have : Fact (1 < q) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  let gen := freeProPGen p (2 * g); let of := freeProPOf p (2 * g); let ret := fpRet p g
  let B := q05 s hodd R1; obtain ⟨hBd, hBs, _, hBe⟩ := w10 (p := p) hodd hR1
  let i0 : Fin (2 * g) := ⟨0, h0g⟩; let i1 : Fin (2 * g) := ⟨1, h1g⟩
  let ix (k : Fin (2 * (g - 1))) : Fin (2 * g) := ⟨k.1 + 2, by omega⟩
  have hi01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have hB1 : q05 s hodd R1 i0 i1 = 1 := by
    let fp {m} (k : Fin m) : HeisenbergFp q :=
      (if k.1 = 0 then 1 else 0, if k.1 = 1 then 1 else 0, 0)
    let lf (fn) := q23 (p := p) (n := 2 * g) hq dvd_rfl fn
    have hc := DFunLike.congr_fun (fpExt (φ := lf fp)
      (ψ := (q23 hq dvd_rfl fp).comp ret) (hL_c hq dvd_rfl fp)
      ((hL_c (p := p) (s := s) hq dvd_rfl fp).comp (fpL_c _)) fun j => by
        have hg1 : lf fp (gen j) = fp j := FreeGroup.lift_apply_of
        change lf fp (gen j) = q23 hq dvd_rfl fp (fpLft _ _)
        rw [hg1, fpL_g]; split_ifs with hj
        · exact (FreeGroup.lift_apply_of (f := fp) (x := ⟨j.1, hj⟩)).symm
        · rw [map_one]; exact pr_00 (if_neg (by omega)) (if_neg (by omega)) rfl) R1
    have hf : (fun k => ((if k = i0 then 1 else 0, if k = i1 then 1 else 0, 0) :
        HeisenbergFp (p ^ s))) = fp := funext fun _ => by simp only [fp, i0, i1, Fin.ext_iff]
    rw [q05s]; change (lf _ R1).2.2 = 1
    rw [hf, hc, MonoidHom.comp_apply, hR1r]
    refine (congrArg (·.2.2) (x34 hq dvd_rfl (g := 1) (FreeGroup.lift fp))).trans ?_
    simp only [Fin.sum_univ_one, Fin.val_zero, FreeGroup.lift_apply_of]; simp [fp]
  let rv (a : Fin (2 * (g - 1))) (k : Fin (2 * g)) : ZMod q :=
    (if k = ix a then 1 else 0) + if k = i0 then B i1 (ix a) else if k = i1 then -B i0 (ix a) else 0
  have hri a b : rv a (ix b) = if a = b then 1 else 0 := by
    simp [rv, Fin.ext_iff, i0, i1, ix, eq_comm]
  have hrB a u : (∑ k, rv a k * B k u) =
      B (ix a) u + B i1 (ix a) * B i0 u - B i0 (ix a) * B i1 u := by
    simp only [rv, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Finset.sum_eq_add i0 i1 hi01 (fun _ _ ⟨c, d⟩ => by simp [c, d]) (by simp) (by simp)]
    simp only [if_true, if_neg hi01.symm]; ring
  have hrlo (a) {u : Fin (2 * g)} (hu : ¬2 ≤ u.1) : (∑ k, rv a k * B k u) = 0 := by
    rcases (by omega : u.1 = 0 ∨ u.1 = 1) with h | h
    · rw [(Fin.ext h : u = i0), hrB]; dsimp only [B]
      rw [hBd, hBs i0 i1, hB1, hBs i0 (ix a)]; ring
    · rw [(Fin.ext h : u = i1), hrB]; dsimp only [B]; rw [hBd, hB1, hBs i1 (ix a)]; ring
  let Bs a b := ∑ k, rv a k * B k (ix b)
  let red := ZMod.castHom (dvd_pow_self p (by omega : s ≠ 0)) (ZMod p)
  obtain ⟨Ms, hMsi, hMsJ⟩ := s5_darb hs (g - 1) Bs
    (fun a => by dsimp only [Bs]; rw [hrB]; dsimp only [B]; rw [hBd]; ring)
    (fun a b => by dsimp only [Bs]; rw [hrB, hrB]; dsimp only [B]; rw [hBs (ix a)]; ring)
    (s6_darbNd hs hg hodd ψ h0m hBe rv hri hrlo)
  let M (c k : Fin (2 * g)) : ZMod q :=
    if hc : 2 ≤ c.1 then ∑ a, Ms ⟨c.1 - 2, by omega⟩ a * rv a k else if c = k then 1 else 0
  let A := Matrix.of M
  have hdet : red A.det ≠ 0 := by
    rw [red.map_det]; refine ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.vecMul_injective_iff_isUnit.mp fun u v h => sub_eq_zero.mp ?_)).ne_zero
    let w := u - v; change w = 0
    have hw j : (∑ i, w i * red (M i j)) = 0 := by
      have hj : (∑ i, u i * red (M i j)) = ∑ i, v i * red (M i j) := congrFun h j
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hj
      exact (Finset.sum_congr rfl fun _ _ => sub_mul _ _ _).trans hj
    have hwi d : w (ix d) = 0 := congrFun (hMsi (fun d => w (ix d)) fun b => by
      have hb := hw (ix b); rw [x7c (by omega)] at hb
      simpa [M, hri, apply_ite red, red, i0, i1, ix] using hb) d
    refine funext fun c => ?_; by_cases hc : 2 ≤ c.1
    · simpa [(Fin.ext (by dsimp [ix]; omega) : ix ⟨c.1 - 2, by omega⟩ = c)] using
        hwi ⟨c.1 - 2, by omega⟩
    · have hk := hw c; rw [Finset.sum_eq_single c (fun i _ hi => by
        by_cases h2 : 2 ≤ i.1
        · rw [(Fin.ext (by dsimp [ix]; omega) : i = ix ⟨i.1 - 2, by omega⟩), hwi, zero_mul]
        · simp [M, dif_neg h2, hi]) (by simp)] at hk; simpa [M, dif_neg hc] using hk
  obtain ⟨uA, huA⟩ : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by
    simpa [ZMod.natCast_zmod_val] using (ZMod.unitOfCoprime A.det.val
      ((hp.out.coprime_iff_not_dvd.mpr fun hd => hdet (by
        rwa [← ZMod.natCast_zmod_val A.det, map_natCast,
          ZMod.natCast_eq_zero_iff])).symm.pow_right s)).isUnit)
  let Q := (uA⁻¹).1; have hAQ : A * Q = 1 := huA ▸ uA.mul_inv
  let img j := q02 fun k => gen k ^ (Q k j).val
  obtain ⟨ψ1, hψg⟩ := x1f img fun l => by
    let x k : FreePQuot p (2 * g) 1 := QuotientGroup.mk (.of k)
    have hxp (k) (a : ℕ) : x k ^ a = x k ^ (a : ZMod p).val := by
      conv_lhs => rw [← Nat.mod_add_div a p]
      rw [pow_add, pow_mul, show x k ^ p = 1 from
        (QuotientGroup.eq_one_iff _).mpr (q17 trivial), one_pow, mul_one,
        ZMod.val_natCast]
    let ev (w : Fin (2 * g) → ZMod p) := q02 fun k => x k ^ (w k).val
    have hev u w : ev (u + w) = ev u * ev w := (fP_cg fun k => by
      rw [← pow_add]; conv_rhs => rw [hxp]
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; rfl).trans
      (fP_mc _ _ fun k _ =>
        Commute.pow_left (q04 (q := p) (k := 0) trivial _) _)
    have hsp (u) (c : ℕ) : ev u ^ c = ev (c • u) := by
      induction c with | zero => simp [ev, fP_1] | succ c ih =>
        rw [pow_succ, ih, ← hev, add_smul, one_smul]
    let S := Subgroup.closure (Set.range fun j => (img j).1 1)
    have hsum : ∀ s : Finset (Fin (2 * g)), ev (∑ j ∈ s, (M j l).val • fun k => red (Q k j)) ∈ S :=
      Finset.induction (by simp [ev, fP_1]) fun j s hj ih => by
        rw [Finset.sum_insert hj, hev, ← hsp]; refine S.mul_mem (S.pow_mem ?_ _) ih
        have hj' : ev (fun k => red (Q k j)) = (img j).1 1 :=
          ((m_fP (fpPrj p _ 1) _).trans (fP_cg fun k => by
            rw [map_pow]; change x k ^ _ = _
            rw [hxp, ← map_natCast red, ZMod.natCast_zmod_val])).symm
        exact hj' ▸ Subgroup.subset_closure ⟨j, rfl⟩
    convert hsum Finset.univ using 1
    refine ((fP_sg (fun k => if k = l then x l else 1) l fun _ e => if_neg e).trans
      (if_pos rfl)).symm.trans (fP_cg fun k => ?_)
    have hk : (∑ j, (M j l).val • red (Q k j)) = if k = l then 1 else 0 := by
      have hc := congrArg red (congrFun (congrFun (huA ▸ uA.inv_mul : Q * A = 1) k) l)
      rw [Matrix.mul_apply, Matrix.one_apply, map_sum, apply_ite red, map_one, map_zero] at hc
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hc
      rw [nsmul_eq_mul, mul_comm, map_mul, ← map_natCast red, ZMod.natCast_zmod_val]; rfl
    rw [Finset.sum_apply]; simp only [Pi.smul_apply]; rw [hk]
    split_ifs with e
    · rw [e, ZMod.val_one p, pow_one]
    · rw [ZMod.val_zero, pow_zero]
  have hψ1r u : ret (ψ1 u) = ret u := DFunLike.congr_fun (fpExt
    (φ := ret.comp ψ1.toMulEquiv.toMonoidHom) (ψ := ret)
    ((fpL_c _).comp ψ1.continuous) (fpL_c _) fun j => by
    have hQl {k : Fin (2 * g)} (hk : k.1 < 2) : Q k j = if k = j then 1 else 0 := by
      have h : (∑ i, M k i * Q i j) = (1 : Matrix _ _ _) k j := congrFun (congrFun hAQ k) j
      simpa [M, dif_neg (by omega : ¬2 ≤ k.1), Matrix.one_apply] using h
    change ret (ψ1 _) = ret _; rw [hψg, m_fP, fP_sg _ j fun k hk => by
      rw [map_pow]; by_cases hk2 : k.1 < 2
      · rw [hQl hk2, if_neg hk, ZMod.val_zero, pow_zero]
      · change fpLft _ _ ^ _ = 1; rw [fpL_g, dif_neg hk2, one_pow], map_pow]
    by_cases hj : j.1 < 2
    · rw [hQl hj, if_pos rfl, ZMod.val_one, pow_one]
    · change fpLft _ _ ^ _ = fpLft _ _; rw [fpL_g, dif_neg hj, one_pow]) u
  have h21 := q2e (φ := ψ1.symm) ψ1.symm.continuous hR1
  obtain ⟨_, hB2s, _, hB2e⟩ := w10 (p := p) hodd h21
  have hψB : Matrix.of (q05 s hodd (ψ1.symm R1)) = A * Matrix.of B * A.transpose := by
    have hfp {m} (t : Fin m → HeisenbergFp q) :
        (q02 t).1 = ∑ r, (t r).1 ∧ (q02 t).2.1 = ∑ r, (t r).2.1 := by
      induction m with
      | zero => exact ⟨rfl, rfl⟩
      | succ _ im => simp only [q36, Fin.sum_univ_succ]
                     exact ⟨congrArg (_ + ·) (im _).1, congrArg (_ + ·) (im _).2⟩
    have hrel : Matrix.of B = Q * Matrix.of (q05 s hodd (ψ1.symm R1)) * Q.transpose :=
      Matrix.ext fun u v => by
        let fn k : HeisenbergFp q := (if k = u then 1 else 0, if k = v then 1 else 0, 0)
        let lf := q23 (p := p) hq dvd_rfl fn
        have h := congrArg (·.2.2) (hB2e hq dvd_rfl (lf.comp ψ1.toMulEquiv.toMonoidHom)
          ((hL_c hq dvd_rfl fn).comp ψ1.continuous))
        have hxy k : (lf (ψ1 (gen k))).1 = Q u k ∧ (lf (ψ1 (gen k))).2.1 = Q v k := by
          rw [hψg]; dsimp only [img]; rw [m_fP]
          obtain ⟨ex, ey⟩ := hfp fun r => lf (gen r ^ (Q r k).val)
          have h1 r : lf (gen r ^ (Q r k).val) = fn r ^ (Q r k).val :=
            (map_pow lf _ _).trans (congrArg (· ^ _) (FreeGroup.lift_apply_of (f := fn) (x := r)))
          rw [ex, ey]; simp only [h1, pr_01 _]; simp [fn]
        change (lf (ψ1 (ψ1.symm R1))).2.2 = _ at h; rw [ψ1.apply_symm_apply] at h
        refine (q05s s hodd R1 u v).trans (h.trans ?_)
        change (∑ i, ∑ j, (lf (ψ1 (gen i))).1 * (lf (ψ1 (gen j))).2.1 * _) = _
        simp only [fun k => (hxy k).1, fun k => (hxy k).2, ZMod.castHom_self, RingHom.id_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hrel, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAQ, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.transpose_mul, hAQ, Matrix.transpose_one, Matrix.mul_one]
  let J (c d : Fin (2 * g)) : ZMod q := if c.1 + 1 = d.1 ∧ c.1 % 2 = 0 then 1
    else if d.1 + 1 = c.1 ∧ d.1 % 2 = 0 then -1 else 0
  have hBJ c d : q05 s hodd (ψ1.symm R1) c d = J c d := by
    have hMB u v : q05 s hodd (ψ1.symm R1) u v = ∑ j, (∑ i, M u i * B i j) * M v j :=
      congrFun (congrFun hψB u) v
    have hhi {u v : Fin (2 * g)} (hu : 2 ≤ u.1) (hv : ¬2 ≤ v.1) :
        q05 s hodd (ψ1.symm R1) u v = 0 := by
      rw [hMB]; simp only [M, dif_pos hu, dif_neg hv, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]; simp only [← Finset.mul_sum, hrlo _ hv, mul_zero, Finset.sum_const_zero]
    by_cases hc : 2 ≤ c.1 <;> by_cases hd : 2 ≤ d.1
    · let c' : Fin (2 * (g - 1)) := ⟨c.1 - 2, by omega⟩
      let d' : Fin (2 * (g - 1)) := ⟨d.1 - 2, by omega⟩
      have h1 j : (∑ i, M c i * B i j) = ∑ a, Ms c' a * ∑ i, rv a i * B i j := by
        simp only [M, dif_pos hc, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]; rfl
      rw [hMB]; simp only [h1, M, dif_pos hd]; rw [x7c (by omega)]
      have hl0 a : (∑ i, rv a i * B i ⟨0, h0g⟩) = 0 := hrlo a (by dsimp; omega)
      have hl1 a : (∑ i, rv a i * B i ⟨1, h1g⟩) = 0 := hrlo a (by dsimp; omega)
      have hri' (b) (k : Fin (2 * (g - 1))) : rv b ⟨k.1 + 2, by omega⟩ = if b = k then 1 else 0 :=
        hri b k
      simp only [hl0, hl1, mul_zero, Finset.sum_const_zero, zero_mul, add_zero, zero_add, hri',
        mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
      rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        by dsimp only [Bs, ix]; ring).trans ((hMsJ c' d').trans
          (by dsimp only [J, c', d']; split_ifs <;> first | rfl | (exfalso; omega)))
    · rw [hhi hc hd]; dsimp only [J]; split_ifs <;> [omega; omega; rfl]
    · rw [hB2s, hhi hd hc, neg_zero]; dsimp only [J]; split_ifs <;> [omega; omega; rfl]
    · rw [hMB]; simp only [M, dif_neg hc, dif_neg hd, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, J]
      rcases eq_or_ne c d with rfl | hne; · simp [B, hBd]
      have := Fin.val_ne_of_ne hne
      rcases (by omega : c.1 = 0 ∧ d.1 = 1 ∨ c.1 = 1 ∧ d.1 = 0) with ⟨a, b⟩ | ⟨a, b⟩
      · rw [(Fin.ext a : c = i0), (Fin.ext b : d = i1)]; dsimp only [B]; rw [hB1]; simp [i0, i1]
      · rw [(Fin.ext a : c = i1), (Fin.ext b : d = i0)]; dsimp only [B]
        rw [hBs i0, hB1]; simp [i0, i1]
  let D := ψ1.symm R1 * (of (demushkinWord q g))⁻¹
  have hD1 : q03 p s (2 * g) 1 D = 1 := by
    rw [map_mul, map_inv, h21, x99, inv_one, mul_one]
  obtain ⟨hDd, hDs, hDz, _⟩ := w10 (p := p) hodd hD1
  have hBD {c d : Fin (2 * g)} (hcd : c < d) : q05 s hodd D c d = 0 := by
    let fn k : HeisenbergFp q := (if k = c then 1 else 0, if k = d then 1 else 0, 0)
    let lf := q23 (p := p) hq dvd_rfl fn
    have h1 : lf (ψ1.symm R1) = s6_hz (J c d) := hBJ c d ▸
      (hB2e hq dvd_rfl lf (hL_c hq dvd_rfl fn)).trans (pr_00 rfl rfl (by
        have hg k : lf (freeProPGen p (2 * g) k) = fn k := FreeGroup.lift_apply_of
        simp only [hg, ZMod.castHom_self, RingHom.id_apply]; simp [fn]))
    have h2 : lf (of (demushkinWord q g)) = s6_hz (J c d) :=
      (x34 hq dvd_rfl (FreeGroup.lift fn)).trans (pr_00 rfl rfl (by
        have := Fin.lt_def.mp hcd; dsimp only [s6_hz, J]
        simp only [FreeGroup.lift_apply_of, if_neg (by omega : ¬(d.1 + 1 = c.1 ∧ d.1 % 2 = 0))]
        dsimp only [fn]; simp only [Fin.ext_iff]; split_ifs with he
        · rw [Finset.sum_eq_single ⟨c.1 / 2, by omega⟩ (fun r _ hr => by
            have : r.1 ≠ c.1 / 2 := Fin.val_ne_of_ne hr
            rw [if_neg (by omega), zero_mul, if_neg (by omega : 2 * r.1 + 1 ≠ c.1), mul_zero,
              sub_zero]) (by simp)]
          dsimp only; rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
            if_neg (by omega)]; ring
        · exact Finset.sum_eq_zero fun _ _ => by
            simp only [ite_mul, one_mul, zero_mul, sub_eq_zero]
            split_ifs <;> first | rfl | (exfalso; omega)))
    rw [q05s]; change (lf D).2.2 = 0
    rw [map_mul, map_inv, h1, h2, mul_inv_cancel]; rfl
  obtain ⟨a, hlt, hD2⟩ := hDz (funext fun c => funext fun d => by
    change q05 _ _ _ _ _ = 0; rcases lt_trichotomy c d with h | rfl | h
    · exact hBD h
    · exact hDd c
    · rw [hDs, hBD h, neg_zero])
  have ha j : a j = 0 := s6_foxZ hg hodd hR1r hDR1 hψ1r hlt hD2 j
  simp only [ha, zero_mul, pow_zero, fP_1, QuotientGroup.mk_one] at hD2
  exact ⟨ψ1, hψ1r, hD2⟩
private lemma x78 {p s g k : ℕ} [hp : Fact p.Prime] (hg : 2 ≤ g) (hodd : Odd p)
    [hq : Fact (p ∣ p ^ s)] (hk : 1 ≤ k) (R : FreeProP p (2 * g))
    (hRr : fpRet p g R = freeProPOf p 2 (demushkinWord (p ^ s) 1))
    (hRD : ∀ j, q01 (x00 p (p ^ s) g) j R = 0) (hRk : q03 p s (2 * g) (k + 1)
      (R * (freeProPOf p (2 * g) (demushkinWord (p ^ s) g))⁻¹) = 1) :
    ∃ α : FreeProP p (2 * g) ≃ₜ* FreeProP p (2 * g),
      (∀ u, fpRet p g (α u) = fpRet p g u) ∧
      (∀ j, q03 p s (2 * g) k
        (α (freeProPGen p (2 * g) j) * (freeProPGen p (2 * g) j)⁻¹) = 1) ∧
      q03 p s (2 * g) (k + 2)
        (α.symm R * (freeProPOf p (2 * g) (demushkinWord (p ^ s) g))⁻¹) = 1 := by
  have h0g : 0 < 2 * g := by omega
  have h1g : 1 < 2 * g := by omega
  let q := p ^ s; have hqo : Odd q := hodd.pow
  let W := FreeGroup (Fin (2 * g)); let of := freeProPOf p (2 * g); let ret := fpRet p g
  have gc (a) {k b} (h : b ∈ qCentral q W k) := q34 a h
  let Rs := demushkinWord q g; let Δ := R * (of Rs)⁻¹
  let πk := QuotientGroup.mk' (qCentral q W (k + 2)); let j1 : Fin (2 * g) := ⟨1, h1g⟩
  let ix (i : Fin (2 * g - 2)) : Fin (2 * g) := ⟨i.1 + 2, by omega⟩
  obtain ⟨w0, hw0⟩ := QuotientGroup.mk_surjective (Δ.1 (s * (k + 2)))
  let sW : FreeGroup (Fin 2) →* W := FreeGroup.lift fun j => .of ⟨j.1, by omega⟩
  have hsec : sW (fRet2 g w0) ∈ qCentral q W (k + 2) := by
    have hr := q2e (φ := ret) (fpL_c _) (u := Δ * (of w0)⁻¹)
      (by rw [map_mul, map_inv, pr_17 le_rfl hw0.symm]; exact mul_inv_cancel _)
    have hΔ : ret Δ = 1 := by rw [map_mul, map_inv, hRr, x52 p q (by omega), mul_inv_cancel]
    rw [map_mul, map_mul, hΔ, map_one, one_mul, map_inv, map_inv, inv_eq_one,
      pr_18] at hr
    exact m_qCl q sW (k + 2) ⟨_, (QuotientGroup.eq_one_iff _).mp hr, rfl⟩
  let w := w0 * (sW (fRet2 g w0))⁻¹
  have hweq : q03 p s (2 * g) (k + 2) Δ = QuotientGroup.mk w := by
    rw [pr_17 le_rfl hw0.symm, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      (QuotientGroup.eq_one_iff _).mpr hsec, inv_one, mul_one]
  have hw : w ∈ qCentral q W (k + 1) ⊓ (fRet2 g).ker := ⟨(QuotientGroup.eq_one_iff _).mp (by
      rw [QuotientGroup.mk_mul, (pr_17 (Nat.mul_le_mul_left s (k + 1).le_succ)
        hw0.symm).symm.trans hRk, one_mul, QuotientGroup.mk_inv, inv_eq_one]
      exact (QuotientGroup.eq_one_iff _).mpr (qCentral_succ_le _ W (k + 1) hsec)),
    by change fRet2 g w = 1; rw [map_mul, map_inv]
       exact mul_inv_eq_one.mpr (DFunLike.congr_fun (FreeGroup.ext_hom (f := MonoidHom.id _)
         (g := (fRet2 g).comp sW) fun j => by
           dsimp only [MonoidHom.id_apply, MonoidHom.comp_apply, sW, fRet2]
           rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, dif_pos j.2]) _)⟩
  obtain ⟨c0, δ0, hδ0, hnf⟩ := s5_rNF hqo hg k hk w hw
  obtain ⟨u1, c1, η1, hu1, hη11, hη1, hel⟩ := x5f hqo hg hk k le_rfl (δ0 j1) (hδ0 j1)
  simp only [Nat.sub_self, pow_zero, pow_one] at hel
  let δ (j : Fin (2 * g)) := if j = j1 then 1 else δ0 j * (η1 j)⁻¹
  have hδ j : δ j ∈ qCentral q W k ⊓ (fRet2 g).ker := by
    dsimp only [δ]; split_ifs; exacts [one_mem _, mul_mem (hδ0 j) (inv_mem (hη1 j))]
  let st (j : Fin (2 * g)) := if j.1 = 0 then u1 else if j.1 = 1 then δ ⟨0, h0g⟩
    else if _ : j.1 % 2 = 0 then (δ ⟨j.1 + 1, by have := j.2; omega⟩)⁻¹
    else δ ⟨j.1 - 1, by have := j.2; omega⟩
  have hst j : st j ∈ qCentral q W k ⊓ (fRet2 g).ker := by
    dsimp only [st]; split_ifs; exacts [hu1, hδ _, inv_mem (hδ _), hδ _]
  let e i := c1 i + (q - c0 i % q); let αW : W →* W := FreeGroup.lift fun j => .of j * st j
  let fp (c : Fin (2 * g - 2) → ℕ) : W := q02 fun i => .of (ix i) ^ (c i * q ^ (k + 1))
  have hpm i m : (FreeGroup.of (ix i) : W) ^ (m * q ^ (k + 1)) ∈ qCentral q W (k + 1) := by
    rw [mul_comm m, pow_mul]; exact pow_mem (x13 _ (k + 1)) m
  have hαR : πk (αW Rs) = πk Rs * πk w * πk (fp e) := by
    have hmk {v} (hv : v ∈ qCentral q W (k + 2)) : πk v = 1 := (QuotientGroup.eq_one_iff _).mpr hv
    have hcj {a b} (ha : a ∈ qCentral q W 1) (hb : b ∈ qCentral q W k) :
        πk (b⁻¹ * a * b) = πk a := by
      rw [cj_gC, map_mul,
        hmk (x01 (by omega) (gC_qC hqo ha hb)), mul_one]
    have hcR (a b) {c} (hc : c ∈ qCentral q W k) :
        πk (groupComm a (b * c)) = πk (groupComm a b) * πk (groupComm a c) := by
      rw [q0b, map_mul, q04 (gc a hc), hcj (gc a trivial) hc]
    have hcI (a) {d} (hd : d ∈ qCentral q W k) : πk (groupComm a d⁻¹) = (πk (groupComm a d))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← hcR a d (inv_mem hd), mul_inv_cancel]; simp [groupComm])
    have hcP (x y) {dx dy} (hx : dx ∈ qCentral q W k) (hy : dy ∈ qCentral q W k) :
        πk (groupComm (x * dx) (y * dy)) =
          πk (groupComm x y) * (πk (groupComm dx y) * πk (groupComm x dy)) := by
      rw [hcR _ y hy, pr_21, map_mul, hcj (gc x trivial) hx, pr_21, map_mul,
        hmk (x01 (by omega) (gC_qC hqo hx hy)), mul_one,
        hcj (x01 (by omega) (gc x hy)) hx, mul_assoc]
    let X (l : ℕ) : W := if h : l < 2 * g then .of ⟨l, h⟩ else 1
    have hcp m : 1 ≤ m → (hm : m ≤ g) → πk (αW (commPairProd m X)) = πk (commPairProd m X) *
        (πk (groupComm u1 (.of j1)) * πk (q02 fun j : Fin (2 * m) =>
          groupComm (.of ⟨j.1, by omega⟩) (δ ⟨j.1, by omega⟩))) := by
      induction m with
      | zero => omega
      | succ m im =>
        intro _ _; rcases m with _ | m
        · have h0 : αW (.of ⟨0, h0g⟩) = .of ⟨0, h0g⟩ * u1 := FreeGroup.lift_apply_of
          have h1 : αW (.of j1) = .of j1 * δ ⟨0, h0g⟩ := FreeGroup.lift_apply_of
          simp only [commPairProd, one_mul, X, dif_pos (by omega : 0 < 2 * g),
            dif_pos (by omega : 1 < 2 * g), q1f αW, h0]
          change πk (groupComm _ (αW (.of j1))) = _; rw [h1, hcP _ _ hu1.1 (hδ _).1]
          change _ = _ * (_ * πk (q02 fun _ : Fin 2 => _)); rw [q36, q36]
          simp only [q02z, mul_one, Fin.val_zero, Fin.val_succ,
            map_mul]
          have h11 : groupComm (.of j1) (δ j1) = 1 := by simp [δ, groupComm]
          change _ = _ * (_ * (_ * πk (groupComm (.of j1) (δ j1)))); rw [h11, map_one, mul_one]
        · rw [commPairProd, map_mul, map_mul, im (by omega) (by omega)]
          let a : Fin (2 * g) := ⟨2 * (m + 1), by omega⟩
          let b : Fin (2 * g) := ⟨2 * (m + 1) + 1, by omega⟩
          simp only [X, dif_pos (by omega : 2 * (m + 1) < 2 * g),
            dif_pos (by omega : 2 * (m + 1) + 1 < 2 * g), q1f αW]
          have ha : αW (.of a) = .of a * (δ b)⁻¹ := (FreeGroup.lift_apply_of (x := a)).trans (by
            dsimp only [st, a]; rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega)])
          have hb : αW (.of b) = .of b * δ a := (FreeGroup.lift_apply_of (x := b)).trans (by
            dsimp only [st, b]; rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega)]; rfl)
          change _ * πk (groupComm (αW (.of a)) (αW (.of b))) = _
          rw [ha, hb, hcP _ _ (inv_mem (hδ b).1) (hδ a).1, ← q08 (.of b) (δ b)⁻¹, map_inv,
            hcI _ (hδ b).1, inv_inv, ← map_mul πk (groupComm u1 _), x88 (q04 (mul_mem
              (gC_L hu1.1 _) (w06 _ _ fun _ => gc _ (hδ _).1))),
            q04 (gc _ (hδ b).1), ← map_mul]
          change _ = _ * (_ * πk (q02 fun _ : Fin (2 * (m + 1) + 2) => _))
          conv_rhs => rw [x53, x53]
          simp only [Fin.val_castSucc, Fin.val_last, map_mul, mul_assoc]; rfl
    dsimp only [Rs]; unfold demushkinWord
    rw [map_mul, map_mul, dif_pos (by omega : 0 < 2 * g), hcp g (by omega) le_rfl]
    have hof1 {a b} (h : a * b⁻¹ ∈ qCentral q W (k + 2)) : πk a = πk b :=
      eq_of_mul_inv_eq_one (by rw [← map_inv, ← map_mul]; exact hmk h)
    have h0q : πk (αW (.of ⟨0, h0g⟩ ^ q)) = πk (.of ⟨0, h0g⟩ ^ q) * πk (u1 ^ q) := by
      have h0 : αW (.of ⟨0, h0g⟩) = .of ⟨0, h0g⟩ * u1 := FreeGroup.lift_apply_of
      obtain ⟨t, ht⟩ := x48 hqo; rw [map_pow, h0,
        hof1 (q1c hqo hk (x := .of ⟨0, h0g⟩) hu1.1), map_mul, map_mul, ht,
        pow_mul, hmk (pow_mem (q17 (gC_L hu1.1 _)) t), mul_one]
    rw [h0q, x88 (q04 (q17 hu1.1)), ← map_mul, mul_assoc]; congr 1
    rw [← mul_assoc (πk (u1 ^ q)), ← map_mul, hof1 hel, hof1 hnf]; simp only [map_mul, mul_assoc]
    have hP2 : πk (groupComm (.of j1) (δ0 j1)) * (πk (q02 fun j => groupComm (.of j) (η1 j)) *
        πk (q02 fun j => groupComm (.of j) (δ j))) =
          πk (q02 fun j => groupComm (.of j) (δ0 j)) := by
      let f1 (j : Fin (2 * g)) := if j = j1 then πk (groupComm (.of j) (δ0 j)) else 1
      rw [← (fP_sg f1 j1 fun _ h => if_neg h).trans (if_pos rfl)]; simp only [m_fP]
      rw [← fP_mc _ _ fun j _ => q04 (gc _ (hη1 j).1) _,
        ← fP_mc _ _ fun j _ => by
          dsimp only [f1]; split_ifs
          exacts [q04 (gc _ (hδ0 j).1) _, (one_mul _).trans (mul_one _).symm]]
      refine fP_cg fun j => ?_; by_cases hj : j = j1
      · subst hj; dsimp only [f1, δ]; rw [if_pos rfl, if_pos rfl, hη11]; simp [groupComm]
      · simp only [f1, δ, if_neg hj, one_mul, hcR _ _ (inv_mem (hη1 j).1), hcI _ (hη1 j).1]
        rw [← mul_assoc, q04 (gc _ (hη1 j).1), mul_assoc, mul_inv_cancel, mul_one]
    have hP1 : πk (fp c1) = πk (fp c0) * πk (fp e) := by
      simp only [fp, m_fP]; rw [← fP_mc _ _ fun i _ => q04 (hpm i (c0 i)) _]
      refine (fP_cg fun i => ?_).symm
      have hd : c0 i + e i = c1 i + (c0 i / q + 1) * q := by
        have := Nat.mod_lt (c0 i) hqo.pos; have := Nat.div_add_mod (c0 i) q
        dsimp only [e]; rw [add_mul, one_mul, mul_comm (c0 i / q)]; omega
      have hk2 : πk ((FreeGroup.of (ix i) : W) ^ ((c0 i / q + 1) * q * q ^ (k + 1))) = 1 := hmk (by
        rw [mul_assoc, ← pow_succ', mul_comm (_ + 1), pow_mul]; exact pow_mem (x13 _ _) _)
      rw [← map_mul, ← pow_add, ← add_mul, hd, add_mul, pow_add, map_mul, hk2, mul_one]
    change _ * (πk (fp c1) * (_ * πk (q02 fun j => groupComm (.of j) (δ j)))) =
      πk (fp c0) * (_ * πk (fp e))
    have hcm y := q04 (w06 _ _ fun i => hpm i (e i)) y
    rw [hP1, ← mul_assoc, ← mul_assoc, q04 (gc _ (hδ0 j1).1)]
    simp only [mul_assoc]; congr 1; rw [← mul_assoc (πk (fp e)), hcm, mul_assoc _ (πk (fp e)), hcm,
      ← mul_assoc, ← mul_assoc, mul_assoc (πk (groupComm _ _)), hP2]
  have hmod j : αW (.of j) * (.of j)⁻¹ ∈ qCentral q W k ⊓ (fRet2 g).ker := by
    dsimp only [αW]; rw [FreeGroup.lift_apply_of]
    exact ⟨Subgroup.Normal.conj_mem inferInstance _ (hst j).1 _,
      Subgroup.Normal.conj_mem inferInstance _ (hst j).2 _⟩
  obtain ⟨α, hαg⟩ := x1f (fun j => of (αW (.of j))) fun j => Subgroup.subset_closure
    ⟨j, eq_of_mul_inv_eq_one ((QuotientGroup.eq_one_iff _).mpr
      (x31 hq.out W 1 (x01 hk (hmod j).1)))⟩
  have hαr u : ret (α u) = ret u := DFunLike.congr_fun (fpExt
    (φ := ret.comp α.toMulEquiv.toMonoidHom) (ψ := ret) ((fpL_c _).comp α.continuous)
    (fpL_c _) fun j => by
    change ret (α _) = _; rw [hαg, pr_18, (eq_of_mul_inv_eq_one
      (by rw [← map_inv (fRet2 g), ← map_mul]; exact (hmod j).2) : fRet2 g _ = _),
      ← pr_18]; rfl) u
  refine ⟨α, hαr, fun j => by rw [hαg]; exact (QuotientGroup.eq_one_iff _).mpr (hmod j).1, ?_⟩
  have hrel : q03 p s (2 * g) (k + 2) (R * (α (of Rs))⁻¹ * of (fp e)) = 1 := by
    have hαo : α (of Rs) = of (αW Rs) := DFunLike.congr_fun
      (FreeGroup.ext_hom (f := α.toMulEquiv.toMonoidHom.comp of) (g := of.comp αW) hαg) Rs
    rw [map_mul, map_inv] at hweq; rw [map_mul, map_mul, map_inv, eq_mul_of_mul_inv_eq hweq, hαo]
    change πk w * πk Rs * (πk (αW Rs))⁻¹ * πk (fp e) = 1
    rw [hαR, q04 hw.1, mul_inv_rev, mul_assoc, mul_assoc (πk (fp e))⁻¹,
      ← q04 (w06 _ _ fun i => hpm i (e i)), ← mul_assoc (πk (fp e))⁻¹, inv_mul_cancel,
      one_mul, mul_inv_cancel]
  let χ := x00 p q g; have hχc := q19 p q g
  have hwp1 : q03 p s (2 * g) (k + 2) (of (fp e)) = 1 := by
    change πk (fp e) = 1; rw [m_fP]; refine (fP_cg fun i => ?_).trans fP_1
    have hdv := x3e hχc (k + 2) (ix i) hrel
    obtain ⟨_, hD1, hDg, hDm⟩ := fD_pr χ hχc (ix i)
    have hχ1 : χ (R * (α (of Rs))⁻¹) = 1 := by rw [map_mul, map_inv, q2a R,
      q2a (α _), hαr, hRr, x52 p q (by omega), mul_inv_cancel]
    have hαD : q01 χ (ix i) (α (of Rs)) = 0 :=
      x35 (α := α.symm) (fun u => by rw [← hαr (α.symm u), α.apply_symm_apply])
        (x54 (by omega)) (ix i)
    rw [hDm, hDm, q2f hχc, hRD, hαD, mul_zero, mul_zero, add_zero, zero_add, hχ1] at hdv
    have hgc r : χ (of (.of (ix r))) = 1 := by
      rw [show χ = _ from x4b p q g]
      exact (dCh_g p q g _).trans (if_neg (by dsimp only [ix]; omega))
    have htr {m} (f : Fin m → Fin (2 * g - 2)) :
        q01 χ (ix i) (of (q02 fun r => .of (ix (f r)) ^ (e (f r) * q ^ (k + 1)))) =
          ∑ r, if f r = i then ((e i * q ^ (k + 1) : ℕ) : ℤ_[p]) else 0 := by
      induction m with | zero => simp [q02z, hD1] | succ m im =>
        have h0c : x00 p q g (of (.of (ix (f 0)))) = 1 := hgc _
        have h0d : q01 (x00 p q g) (ix i) (of (.of _)) = if f 0 = i then 1 else 0 :=
          (hDg (ix (f 0))).trans (if_congr (by
              simp only [Fin.ext_iff, Nat.add_right_cancel_iff, ix]) rfl rfl)
        rw [q36, map_mul, hDm, Fin.sum_univ_succ, ← im fun r => f r.succ, map_pow, map_pow,
          hgc, one_pow, q1b hχc, h0d, h0c]; change _ * _ + 1 * _ = _
        rw [one_mul]; congr 1; split_ifs with h0
        · subst h0; change (∑ _ ∈ _, (1 : ℤ_[p]) ^ _) * 1 = _; simp
        · exact mul_zero _
    change _ ∣ 1 * _ at hdv; rw [one_mul, htr fun r => r] at hdv
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hdv; obtain ⟨z, hz⟩ := hdv
    have he : p ^ s ∣ e i := x3d ⟨z, mul_left_cancel₀
      (pow_ne_zero (k + 1) (pow_ne_zero s (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
      (by dsimp only [q] at hz; rw [pow_succ'] at hz; push_cast at hz ⊢; linear_combination hz)⟩
    obtain ⟨t, ht⟩ := he
    have h1 : πk (.of (ix i) ^ q ^ (k + 2)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (x13 _ (k + 2))
    rw [(by dsimp only [q]; rw [ht, pow_succ']; ring : e i * q ^ (k + 1) = q ^ (k + 2) * t),
      pow_mul, map_pow, h1, one_pow]
  rw [map_mul, hwp1, mul_one] at hrel; simpa only [map_mul, map_inv, α.symm_apply_apply] using
    q2e (φ := α.symm) α.symm.continuous hrel
private lemma s6_stdB (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s g : ℕ} (hs : 1 ≤ s) (hg : 2 ≤ g) [hq : Fact (p ∣ p ^ s)]
    (π : DemushkinGroup p (p ^ s) g →* DemushkinGroup p (p ^ s) 1)
    (hπc : Continuous π) (hπs : Function.Surjective π)
    (hno : let _ : TopologicalSpace (HeisenbergFp p) := ⊥; ¬ HasHeisenbergLift p π)
    (hχ_eq : dualizingChar p (p ^ s) g = (dualizingChar p (p ^ s) 1).comp π) :
    ∃ x : Fin (2 * g) → DemushkinGroup p (p ^ s) g,
      (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
      demushkinRelator (p ^ s) (2 * g - 2) (fun i => x (i.cast (by omega))) = 1 ∧
      π (x ⟨0, by omega⟩) = demushkinGen p (p ^ s) 1 0 ∧
      π (x ⟨1, by omega⟩) = demushkinGen p (p ^ s) 1 1 ∧
      ∀ j : Fin (2 * g), 2 ≤ j.1 → π (x j) = 1 := by
  let q := p ^ s; obtain ⟨φ0, hφ0⟩ := x9b (by omega) hπc hπs
  let gen := freeProPGen p (2 * g); let ret := fpRet p g; let of := freeProPOf p (2 * g)
  let Rs := of (demushkinWord q g); let R0 := φ0.symm Rs
  let χ := x00 p q g; have hχc := q19 p q g
  have hχφ : χ.comp φ0.symm.toMulEquiv.toMonoidHom = χ := MonoidHom.ext fun z => by
    change x00 p q g (φ0.symm z) = x00 p q g z; conv_rhs => rw [← φ0.apply_symm_apply z]
    rw [q2a (φ0.symm z), x4b p q g, MonoidHom.comp_apply, hχ_eq, MonoidHom.comp_apply, hφ0, x4b]
    rfl
  let mk := demushkinMk p q g; let N0 := (demushkinRelSub p q g).comap φ0.toMulEquiv.toMonoidHom
  let ncl (r : FreeProP p (2 * g)) := (Subgroup.normalClosure ({r} : Set _)).topologicalClosure
  have : N0.Normal := Subgroup.Normal.comap inferInstance _
  have hR0 : R0 ∈ N0 := by
    change φ0 R0 ∈ demushkinRelSub p q g; rw [φ0.apply_symm_apply]
    exact subset_closure (Subgroup.subset_normalClosure rfl)
  have hN0 {u} (hu : u ∈ N0) : u ∈ ncl R0 := by
    let M := (ncl R0).comap φ0.symm.toMulEquiv.toMonoidHom
    have : M.Normal := Subgroup.Normal.comap (Subgroup.is_normal_topologicalClosure _) _
    have h : φ0.symm (φ0 u) ∈ ncl R0 := closure_minimal (t := (M : Set _))
      (Subgroup.normalClosure_le_normal
        (by rintro _ rfl; exact subset_closure (Subgroup.subset_normalClosure rfl)))
      ((Subgroup.isClosed_topologicalClosure _).preimage φ0.symm.continuous)
      (hu : φ0 u ∈ closure _)
    rwa [φ0.symm_apply_apply] at h
  have h01 : mk (φ0 R0) = 1 := (QuotientGroup.eq_one_iff _).mpr hR0
  have : (demushkinRelSub p q 1).Normal := instNormalDemushkinRelSub p q 1
  have hR0r : ret R0 ∈ demushkinRelSub p q 1 :=
    (QuotientGroup.eq_one_iff (N := demushkinRelSub p q 1) _).mp
      (by change demushkinMk _ _ 1 _ = 1; rw [← hφ0, h01, map_one])
  let sec := fpLft fun j : Fin 2 => gen ⟨j.1, by omega⟩
  have hsr u : ret (sec u) = u := DFunLike.congr_fun (fpExt (φ := ret.comp sec)
    (ψ := MonoidHom.id _) ((fpL_c _).comp (fpL_c _)) continuous_id
    fun j => by change fpLft _ (fpLft _ _) = _
                rw [fpL_g, fpL_g, dif_pos j.2]; rfl) u
  obtain ⟨hψc, hψs, hψR, hψk⟩ := s5_f2H p q hodd
  have hψn : fp2H p (ret R0) ≠ 1 := fun h1 => hno (by
    let θ := (fp2H p).comp (ret.comp φ0.symm.toMulEquiv.toMonoidHom)
    have hθc : Continuous θ := hψc.comp ((fpL_c _).comp φ0.symm.continuous)
    refine ⟨pr_02 θ hθc h1, hθc.quotient_lift _, fun h => ?_, fun x hx => ?_⟩
    · obtain ⟨u, rfl⟩ := hψs h; exact ⟨mk (φ0 (sec u)), by
        change fp2H p (ret (φ0.symm (φ0 _))) = _; rw [φ0.symm_apply_apply, hsr]⟩
    · obtain ⟨u, rfl⟩ := dMk_s _ _ _ x
      exact hψk _ ((QuotientGroup.eq_one_iff (N := demushkinRelSub p q 1) _).mp
        (by change demushkinMk _ _ 1 (ret (φ0.symm u)) = 1; rwa [← hφ0, φ0.apply_symm_apply])))
  obtain ⟨R1, hR1, hR1r⟩ : ∃ R1 ∈ N0, ret R1 = freeProPOf p 2 (demushkinWord q 1) := by
    let K := N0.map ret; have _ : K.Normal := ⟨by rintro _ ⟨a, ha, rfl⟩ c; exact
      ⟨sec c * a * (sec c)⁻¹, Subgroup.Normal.conj_mem inferInstance a ha _, by
          simp only [map_mul, hsr, map_inv]⟩⟩
    have hm : freeProPOf p 2 (demushkinWord q 1) ∈
        closure (Subgroup.normalClosure ({ret R0} : Set _) : Set _) := by
      change _ ∈ (Subgroup.normalClosure _).topologicalClosure
      rw [x89 hodd hR0r hψc (by rw [hψR]; exact ⟨rfl, rfl⟩) hψn]
      exact subset_closure (Subgroup.subset_normalClosure rfl)
    exact closure_minimal (t := (K : Set _))
      (Subgroup.normalClosure_le_normal (by rintro _ rfl; exact ⟨R0, hR0, rfl⟩))
      ((((Subgroup.isClosed_topologicalClosure _).preimage φ0.continuous).isCompact.image
        (fpL_c _)).isClosed) hm
  have hDR1 i : q01 χ i R1 = 0 := by
    obtain ⟨hc, h1, _, hm⟩ := fD_pr χ hχc i
    let f : FreeProP p (2 * g) →* ZpSemidirect p q :=
      { toFun := fun u => (q01 χ i u, χ u), map_one' := Prod.ext h1 (map_one χ)
        map_mul' := fun u v => Prod.ext (hm u v) (map_mul χ u v) }
    have _ := instT2ZpSemidirect p q
    exact congrArg Prod.fst (closure_minimal (t := (f.ker : Set _))
      (Subgroup.normalClosure_le_normal (by
        rintro _ rfl; refine Prod.ext (by
          change q01 _ i (φ0.symm.toMulEquiv.toMonoidHom Rs) = 0
          rw [q26 hχc φ0.symm.continuous i Rs, hχφ]
          exact Finset.sum_eq_zero fun j _ => by
            rw [(x54 (by omega) j : q01 χ j Rs = 0), zero_mul]) ?_
        change (χ.comp φ0.symm.toMulEquiv.toMonoidHom) Rs = 1; rw [hχφ]
        rw [show χ = _ from x4b p q g, MonoidHom.comp_apply]
        exact (congrArg (dualizingChar p q g) (φ0.apply_symm_apply Rs ▸ h01)).trans (map_one _)))
      (isClosed_singleton.preimage (hc.prodMk hχc)) (hN0 hR1))
  have h1q : q03 p s (2 * g) 1 R1 = 1 := closure_minimal
    (t := ((q03 p s (2 * g) 1).ker : Set _)) (Subgroup.normalClosure_le_normal
      (by rintro _ rfl; exact q2e (φ := φ0.symm) φ0.symm.continuous (x99 p s g)))
    (isClosed_singleton.preimage (w1d p s (2 * g) 1)) (hN0 hR1)
  have h0_1 : R0 ∈ ncl R1 := by
    dsimp only [ncl]
    rw [x89 hodd (hN0 hR1) (ψ := (fp2H p).comp
      ret) (hψc.comp (fpL_c _)) (hψk _ hR0r) fun h => by
      rw [MonoidHom.comp_apply, hR1r, hψR] at h; exact one_ne_zero (congrArg (·.2.2) h)]
    exact subset_closure (Subgroup.subset_normalClosure rfl)
  obtain ⟨ψ1, hψr, hψ2⟩ := x61 hs hg hodd φ0.symm h1q h0_1 hR1r hDR1
  let St n := {β : FreeProP p (2 * g) ≃ₜ* FreeProP p (2 * g) //
    (∀ u, ret (β u) = ret u) ∧ q03 p s (2 * g) (n + 2) (β.symm R1 * Rs⁻¹) = 1}
  have hnx (n) (st : St n) :
      ∃ st' : St (n + 1), ∀ j, (st'.1 (gen j)).1 (n + 1) = (st.1 (gen j)).1 (n + 1) := by
    obtain ⟨β, hβr, hβk⟩ := st
    obtain ⟨α, hαr, hαj, hαR⟩ := x78 hg hodd n.succ_pos (β.symm R1)
      (by rw [← hβr, β.apply_symm_apply, hR1r]) (x35 hβr hDR1) hβk
    refine ⟨⟨α.trans β, fun u => (hβr _).trans (hαr u), hαR⟩, fun j => eq_of_mul_inv_eq_one ?_⟩
    have h1 := x0c (φ := β) β.continuous (x3c hs le_rfl (hαj j))
    rwa [map_mul, map_inv] at h1
  let sq : ∀ n, St n := Nat.rec ⟨ψ1, hψr, hψ2⟩ fun n c => Classical.choose (hnx n c)
  have hsq n := Classical.choose_spec (hnx n (sq n))
  obtain ⟨Φ, hΦg⟩ := x1f (fun j => ⟨fun k => ((sq k).1 (gen j)).1 k,
      fun k => (congrArg (freePQuotStep p (2 * g) k) (hsq k j)).trans (((sq k).1 _).2 k)⟩)
    fun l => by
      obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective ((ψ1.symm (gen l)).1 1)
      have h1 := x0c (φ := ψ1) ψ1.continuous (u := ψ1.symm (gen l) * (of w)⁻¹)
        (mul_inv_eq_one.mpr hw.symm)
      rw [map_mul, map_inv, ψ1.apply_symm_apply] at h1
      have he : QuotientGroup.mk (.of l) = (ψ1 (of w)).1 1 := eq_of_mul_inv_eq_one h1; rw [he]
      exact FreeGroup.induction_on (motive := fun w => (ψ1 (of w)).1 1 ∈ _) w
        (by rw [map_one, map_one]; exact one_mem _) (fun j => Subgroup.subset_closure ⟨j, hsq 0 j⟩)
        (fun _ h => by simp only [map_inv]; exact inv_mem h)
        fun _ _ a b => by simp only [map_mul]; exact mul_mem a b
  have hΦR : Φ Rs = R1 := Subtype.ext (funext fun k => by
    have h1 := x0c (φ := (sq k).1) (sq k).1.continuous
      (x3c hs (by omega : k ≤ k + 2) (sq k).2.2)
    rw [map_mul, map_inv, (sq k).1.apply_symm_apply] at h1
    exact (DFunLike.congr_fun (FreeGroup.ext_hom
      (f := (fpPrj p _ k).comp (Φ.toMulEquiv.toMonoidHom.comp of))
      (g := (fpPrj p _ k).comp ((sq k).1.toMulEquiv.toMonoidHom.comp of))
      fun j => congrArg (·.1 k) (hΦg j)) _).trans (eq_of_mul_inv_eq_one h1).symm)
  let Ψ := Φ.trans φ0; let x (j) := mk (Ψ (gen j))
  have hπx j : π (x j) = demushkinMk p q 1 (fpLft _ (gen j)) := (hφ0 _).trans
    (congrArg _ (Subtype.ext (funext fun k => by
      obtain ⟨m, hm⟩ := pr_08 (((isOpen_discrete ({1} : Set _)).preimage
        ((fpP_c p 2 k).comp (fpL_c _))).mem_nhds (by simp))
      have h1 : (ret (Φ (gen j) * ((sq m).1 (gen j))⁻¹)).1 k = 1 :=
        hm (mul_inv_eq_one.mpr (congrArg (·.1 m) (hΦg j)))
      rw [map_mul, map_inv] at h1
      exact (eq_of_mul_inv_eq_one h1).trans (congrArg (·.1 k) ((sq m).2.1 _)))))
  refine ⟨x, top_unique fun a _ => ?_, ?_,
    by rw [hπx, fpL_g, dif_pos (by omega : 0 < 2)]; rfl,
    by rw [hπx, fpL_g, dif_pos (by omega : 1 < 2)]; rfl,
    fun j hj => by rw [hπx, fpL_g, dif_neg (by omega), map_one]⟩
  · obtain ⟨u, rfl⟩ := dMk_s _ _ _ a
    let L := (Subgroup.closure (Set.range x)).topologicalClosure.comap
      (mk.comp Ψ.toMulEquiv.toMonoidHom)
    have hL : Ψ.symm u ∈ L := closure_minimal ((Subgroup.closure_le L).mpr
      (Set.range_subset_iff.mpr fun j => subset_closure (Subgroup.subset_closure ⟨j, rfl⟩)))
      ((Subgroup.isClosed_topologicalClosure _).preimage ((dMk_c p q g).comp
        Ψ.continuous)) (by change _ ∈ ((Subgroup.closure (Set.range gen)).topologicalClosure :
          Set (FreeProP p (2 * g))); rw [pr_04]; trivial)
    exact Ψ.apply_symm_apply u ▸ (hL : mk (Ψ _) ∈ _)
  · exact (mDW_r q (by omega)
      (mk.comp (Ψ.toMulEquiv.toMonoidHom.comp of))).symm.trans
      ((QuotientGroup.eq_one_iff _).mpr (by change φ0 (Φ Rs) ∈ _; rwa [hΦR]))

/-- Equivariant Demushkin basis criterion for genus `1`. -/
theorem equivariant_demushkin_basis_iff (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s g : ℕ} (hs : 1 ≤ s) (hg : 2 ≤ g) [hq : Fact (p ∣ p ^ s)]
    (π : DemushkinGroup p (p ^ s) g →* DemushkinGroup p (p ^ s) 1)
    (hπc : Continuous π) (hπs : Function.Surjective π) :
    let q := p ^ s
    (∃ (x : Fin (2 * g) → DemushkinGroup p q g) (y : Fin 2 → DemushkinGroup p q 1),
      (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
      demushkinRelator q (2 * g - 2)
        (fun i => x (i.cast (Nat.sub_add_cancel
          (Nat.mul_le_mul_left 2 (Nat.one_le_of_lt hg))))) = 1 ∧
      (Subgroup.closure (Set.range y)).topologicalClosure = ⊤ ∧
      demushkinRelator q 0 y = 1 ∧
      π (x ⟨0, Nat.mul_pos Nat.zero_lt_two (Nat.zero_lt_of_lt hg)⟩) = y 0 ∧
      π (x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two
        (Nat.mul_le_mul_left 2 (Nat.one_le_of_lt hg))⟩) = y 1 ∧
      ∀ j : Fin (2 * g), 2 ≤ j.1 → π (x j) = 1) ↔
    (¬ HasHeisenbergLift p π ∧
      dualizingChar p (p ^ s) g = (dualizingChar p (p ^ s) 1).comp π) := by
  have h0g : 0 < 2 * g := by omega
  have h1g : 1 < 2 * g := by omega
  refine ⟨?_, fun ⟨hno, hχ⟩ => ?_⟩
  · rintro ⟨x, y, hxg, hxr, hyg, hyr, hπ0, hπ1, hπk⟩
    have hd u : u ∈ closure (Subgroup.closure (Set.range x) :
        Set (DemushkinGroup p (p ^ s) g)) := by
      change u ∈ ((Subgroup.closure (Set.range x)).topologicalClosure :
        Set (DemushkinGroup p (p ^ s) g)); rw [hxg]; trivial
    refine ⟨fun ⟨ψ, hψc, hψs, hψk⟩ => ?_, ?_⟩
    · have hcl (H : Subgroup (HeisenbergFp p)) (hH : ∀ j, ψ (x j) ∈ H) (h) : h ∈ H := by
        obtain ⟨u, rfl⟩ := hψs h; exact closure_minimal (t := (H.comap ψ : Set _))
          ((Subgroup.closure_le (H.comap ψ)).mpr (Set.range_subset_iff.mpr hH))
          ((isClosed_discrete _).preimage hψc) (hd u)
      obtain ⟨_, hc⟩ := hq.out; have hr := (congrArg ψ hxr).trans (map_one ψ)
      unfold demushkinRelator at hr; rw [map_mul, map_pow, (congrArg (_ ^ ·) hc).trans
        (by rw [pow_mul, hFp_p _ hodd, one_pow]), one_mul,
        (by omega : (2 * g - 2) / 2 + 1 = g), x47 ψ _ (by omega) fun r _ _ => by
          rw [dif_pos (by omega), dif_pos (by omega), w0a]
          have h := hψk _ (hπk ⟨2 * r, by omega⟩ (by dsimp; omega))
          change s6_hz ((ψ (x ⟨2 * r, _⟩)).1 * _ - (ψ (x ⟨2 * r, _⟩)).2.1 * _) = 1
          rw [h.1, h.2]; simp only [zero_mul, sub_zero]; rfl,
        dif_pos (by omega), dif_pos (by omega), w0a] at hr
      have h01 : (ψ (x ⟨0, h0g⟩)).1 * (ψ (x ⟨1, h1g⟩)).2.1 -
          (ψ (x ⟨0, h0g⟩)).2.1 * (ψ (x ⟨1, h1g⟩)).1 = 0 := congrArg (·.2.2) hr
      have hct (a : HeisenbergFp p) (ha : ∀ j, (ψ (x j)).1 * a.2.1 - (ψ (x j)).2.1 * a.1 = 0) :
          a ∈ heisenbergCenter p := by
        let μ : HeisenbergFp p →* Multiplicative (ZMod p) := ⟨⟨fun h => .ofAdd
          (h.1 * a.2.1 - h.2.1 * a.1), by
            change Multiplicative.ofAdd ((0 : ZMod p) * _ - 0 * _) = 1; simp only [zero_mul,
              sub_self, ofAdd_zero]⟩,
          fun u v => by change (u.1 + v.1) * _ - (u.2.1 + v.2.1) * _ = (_ - _) + (_ - _); ring⟩
        have hμ (x : HeisenbergFp p) : x.1 * a.2.1 - x.2.1 * a.1 = 0 :=
          congrArg Multiplicative.toAdd (hcl μ.ker ha x)
        exact ⟨by simpa using hμ (0, 1, 0), by simpa using hμ (1, 0, 0)⟩
      refine one_ne_zero (hcl (heisenbergCenter p) (fun i => hct _ fun j => ?_) (1, 0, 0)).1
      by_cases hj : 2 ≤ j.1; · have h := hψk _ (hπk j hj); rw [h.1, h.2]; ring
      by_cases hi : 2 ≤ i.1; · have h := hψk _ (hπk i hi); rw [h.1, h.2]; ring
      rcases eq_or_ne j i with rfl | hne; · ring
      have := Fin.val_ne_of_ne hne
      rcases (by omega : j.1 = 0 ∧ i.1 = 1 ∨ j.1 = 1 ∧ i.1 = 0) with ⟨a, b⟩ | ⟨a, b⟩
      · rwa [(Fin.ext a : j = ⟨0, h0g⟩), (Fin.ext b : i = ⟨1, h1g⟩)]
      · rw [(Fin.ext a : j = ⟨1, h1g⟩), (Fin.ext b : i = ⟨0, h0g⟩)]
        linear_combination -h01
    · have hGx := (dualizingChar_unique p (p ^ s) (by omega)).1 x hxg hxr
      have hHy := (dualizingChar_unique p (p ^ s) (g := 1) le_rfl).1 y hyg hyr
      let L := (dualizingChar p (p ^ s) g).eqLocus ((dualizingChar p (p ^ s) 1).comp π)
      refine MonoidHom.ext fun a => closure_minimal (t := (L : Set _))
        ((Subgroup.closure_le L).mpr (Set.range_subset_iff.mpr fun j => ?_))
        (isClosed_eq (dCh_c _ _ g) ((dCh_c _ _ 1).comp hπc)) (hd a)
      change dualizingChar _ _ g (x j) = dualizingChar _ _ 1 (π (x j)); rw [hGx j]
      by_cases hj : 2 ≤ j.1
      · rw [if_neg (by omega), hπk j hj, map_one]
      · rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h | h
        · simp [(Fin.ext h : j = ⟨0, h0g⟩), hπ0, hHy 0]
        · simp [(Fin.ext h : j = ⟨1, h1g⟩), hπ1, hHy 1]
  · obtain ⟨x, hxt, hxr, h0, h1, hk⟩ :=
      s6_stdB p hodd hs hg π hπc hπs hno hχ
    exact ⟨x, demushkinGen p (p ^ s) 1, hxt, hxr, dG_tC _ _ 1,
      dG_rl _ _ le_rfl, h0, h1, hk⟩

end ProPDemushkinMain2

section ProPDemushkinFinal

open Polynomial Subgroup QuotientGroup IntermediateField IsAlgClosed
private lemma pr_05 {p : ℕ} [hp : Fact p.Prime] (m : ℕ) (a : ℤ_[p]) :
    PadicInt.toZModPow m a = 0 ↔ (p : ℤ_[p]) ^ m ∣ a := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
private lemma s7_eq0 {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (h : ∀ m, (p : ℤ_[p]) ^ m ∣ z) : z = 0 :=
  norm_le_zero_iff.mp <| le_of_forall_pos_lt_add fun _ hε => by
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
    simpa only [zero_add] using ((q13 p m z).mp (h m)).trans_lt hm
private lemma q30 {p q : ℕ} [Fact p.Prime] [Fact (p ∣ q)] (u : OnePlusQ p q)
    (n : ℕ) : (u ^ n).1 = u.1 ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ]; exact congrArg (· * u.1) ih
private lemma q16 (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    (1 - (q : ℤ_[p])) * (dualizingUnit p q).1 = 1 := by
  have h := congrArg Subtype.val (inv_mul_cancel (dualizingUnit p q))
  rwa [show ((dualizingUnit p q)⁻¹ * _).1 = _ * _ from rfl, pr_20] at h
private lemma x07 (p s : ℕ) [Fact p.Prime] [Fact (p ∣ p ^ s)] :
    (dualizingUnit p (p ^ s)).1 = 1 + (p : ℤ_[p]) ^ s * (dualizingUnit p (p ^ s)).1 := by
  linear_combination (by simpa only [Nat.cast_pow] using q16 p (p ^ s) :
    (1 - (p : ℤ_[p]) ^ s) * (dualizingUnit p (p ^ s)).1 = 1)
private lemma q22 {p q g : ℕ} {P : DemushkinGroup p q g → Prop} (hc : IsClosed {z | P z})
    (hg : ∀ j, P (demushkinGen p q g j)) (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b))
    (hi : ∀ a, P a → P a⁻¹) (z : DemushkinGroup p q g) : P z :=
  closure_minimal (fun _ => closure_induction (p := fun v _ => P v)
    (by rintro _ ⟨j, rfl⟩; exact hg j) h1 (fun a b _ _ => hm a b) (fun a _ => hi a)) hc
    (show z ∈ ((Subgroup.closure (Set.range (demushkinGen p q g))).topologicalClosure : Set _) by
      rw [dG_tC]; trivial)

private lemma q31 {G H : Type*} [Group G] [Group H] (φ : G →* H) {q g : ℕ}
    (hg : 1 ≤ g) (x : Fin (2 * g) → G) (ht : ∀ r, 1 ≤ r → (hr : 2 * r + 1 < 2 * g) →
      groupComm (φ (x ⟨2 * r, by omega⟩)) (φ (x ⟨2 * r + 1, hr⟩)) = 1) :
    φ (demushkinRelator q (2 * g - 2) (fun i => x (i.cast (by omega)))) =
      φ (x ⟨0, by omega⟩) ^ q * groupComm (φ (x ⟨0, by omega⟩)) (φ (x ⟨1, by omega⟩)) := by
  unfold demushkinRelator; rw [show (2 * g - 2) / 2 + 1 = g by omega, map_mul, map_pow,
    x47 φ _ hg fun r h1 h2 => by simpa [show 2 * r < 2 * g - 2 + 2 by omega,
      show 2 * r + 1 < 2 * g - 2 + 2 by omega] using ht r h1 (by omega)]
  simp only [dif_pos (by omega : 0 < 2 * g - 2 + 2), dif_pos (by omega : 1 < 2 * g - 2 + 2)]; rfl
private lemma pr_10 {A B ι : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] (e : A ≃ₜ* B) (y : ι → A) :
    _root_.closure ((normalClosure (Set.range (e ∘ y)) : Subgroup B) : Set B) =
      e '' _root_.closure ((normalClosure (Set.range y) : Subgroup A) : Set A) := by
  rw [Set.range_comp, show (e : A → B) = e.toMonoidHom from rfl,
    ← map_normalClosure _ e.toMonoidHom e.surjective, Subgroup.coe_map]
  exact (e.toHomeomorph.image_closure _).symm

/-- Depth-`k` dualizing-character obstruction to equivariant Demushkin bases (`g ≥ 2`, `k ≥ 1`). -/
theorem depth_k_dualizing_obstruction (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s g k : ℕ} (hs : 1 ≤ s) (hg : 2 ≤ g) (hk : 1 ≤ k) [Fact (p ∣ p ^ s)] :
    ∃ π : DemushkinGroup p (p ^ s) g →* DemushkinGroup p (p ^ s) 1,
      Continuous π ∧ Function.Surjective π ∧
      ¬ HasHeisenbergLift p π ∧
      IsClosedNormalGenByLe (DemushkinGroup p (p ^ s) g)
        (π.ker : Set (DemushkinGroup p (p ^ s) g)) (2 * g - 2) ∧
      (∀ z : DemushkinGroup p (p ^ s) g, ((p ^ s : ℕ) : ℤ_[p]) ^ k ∣
          ((dualizingChar p (p ^ s) g z).1 - (dualizingChar p (p ^ s) 1 (π z)).1)) ∧
      (∃ z : DemushkinGroup p (p ^ s) g, ¬ ((p : ℤ_[p]) * ((p ^ s : ℕ) : ℤ_[p]) ^ k) ∣
          ((dualizingChar p (p ^ s) g z).1 - (dualizingChar p (p ^ s) 1 (π z)).1)) ∧
      ¬ ∃ (x : Fin (2 * g) → DemushkinGroup p (p ^ s) g)
          (y : Fin 2 → DemushkinGroup p (p ^ s) 1),
          (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
          demushkinRelator (p ^ s) (2 * g - 2)
            (fun i => x (i.cast (Nat.sub_add_cancel
              (Nat.mul_le_mul_left 2 (Nat.one_le_of_lt hg))))) = 1 ∧
          (Subgroup.closure (Set.range y)).topologicalClosure = ⊤ ∧
          demushkinRelator (p ^ s) 0 y = 1 ∧
          π (x ⟨0, Nat.mul_pos Nat.zero_lt_two (Nat.zero_lt_of_lt hg)⟩) = y 0 ∧
          π (x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two
            (Nat.mul_le_mul_left 2 (Nat.one_le_of_lt hg))⟩) = y 1 ∧
          ∀ j : Fin (2 * g), 2 ≤ j.1 → π (x j) = 1 := by
  set q := p ^ s with hqd; let m := q ^ (k - 1)
  let im : Fin (2 * g) → FreeProP p 2 := fun j => if j.1 = 0 then freeProPGen p 2 0
    else if j.1 = 1 then freeProPGen p 2 1 else if j.1 = 3 then freeProPGen p 2 1 ^ m else 1
  let φ := (demushkinMk p q 1).comp (fpLft im)
  have hφc : Continuous φ := (dMk_c p q 1).comp (fpL_c im)
  have hφg j : φ (freeProPGen p (2 * g) j) = demushkinMk p q 1 (im j) := by
    simp only [MonoidHom.coe_comp, Function.comp_apply, fpL_g, φ]
  have hφr : φ (freeProPOf p (2 * g) (demushkinWord q g)) = 1 :=
    (mDW_r q (by omega) (φ.comp (freeProPOf p (2 * g)))).trans
      ((q31 (.id _) (by omega) (fun j => φ (freeProPGen p (2 * g) j)) fun r hr _ => by
        change groupComm (φ _) (φ _) = 1; rw [hφg]; dsimp only [im]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp [groupComm]).trans
        (by simpa [demushkinRelator, commPairProd, hφg, im, demushkinGen] using
          dG_rl p q (g := 1) le_rfl))
  let π := pr_02 φ hφc hφr; have hπc : Continuous π := pr_19 φ hφc hφr
  have hπs : Function.Surjective π := q22 (P := (· ∈ π.range))
    (isCompact_range hπc).isClosed
    (fun j => by fin_cases j <;> [exact ⟨demushkinGen p q g ⟨0, by omega⟩, hφg _⟩;
      exact ⟨demushkinGen p q g ⟨1, by omega⟩, hφg _⟩])
    (one_mem _) (fun _ _ => π.range.mul_mem) (fun _ => π.range.inv_mem)
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hno : ¬ HasHeisenbergLift p π := fun ⟨ψ, hψc, hψs, hψk⟩ => by
    have hz {z} (h : z ∈ heisenbergCenter p) (a) : Commute z a :=
      (mem_center_iff.mp (pr_07 p h) a).symm
    have hec (j : Fin (2 * g)) (a : j.1 ≠ 0) (b : j.1 ≠ 1) (c : j.1 ≠ 3) :
        ψ (demushkinGen p q g j) ∈ heisenbergCenter p :=
      hψk _ (by change φ _ = 1; simp [hφg, im, a, b, c])
    have hr := (q31 ψ (by omega) (demushkinGen p q g) fun r hr hlt => by
      have c := hz (hec ⟨2 * r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (ψ (demushkinGen p q g ⟨2 * r + 1, hlt⟩))
      unfold groupComm; rw [mul_assoc, c.eq]; simp only [← mul_assoc, inv_mul_cancel_right,
          inv_mul_cancel]).symm.trans
      ((congrArg ψ (dG_rl p q (by omega))).trans (map_one ψ))
    rw [show ∀ a : HeisenbergFp p, a ^ q = 1 from fun a => by
      rw [hqd, show s = 1 + (s - 1) by omega, pow_add, pow_one, pow_mul,
        hFp_p p hodd, one_pow], one_mul] at hr
    set a0 := ψ (demushkinGen p q g ⟨0, by omega⟩); set a1 := ψ (demushkinGen p q g ⟨1, by omega⟩)
    have h01 : Commute a0 a1 := (show a1 * a0 = a0 * a1 by
      unfold groupComm at hr; simpa only [mul_one, mul_assoc, mul_inv_cancel_left, a1,
        a0] using congrArg ((a1 * a0) * ·) hr.symm).symm
    have hm : ∀ z, ψ z ∈ Subgroup.closure ({a0, a1} ∪ (heisenbergCenter p : Set _)) :=
      q22 ((isClosed_discrete _).preimage hψc) (fun j => by
        by_cases h0 : j.1 = 0
        · exact (Fin.ext h0 : j = ⟨0, by omega⟩) ▸ Subgroup.subset_closure (.inl (.inl rfl))
        by_cases h1 : j.1 = 1
        · exact (Fin.ext h1 : j = ⟨1, by omega⟩) ▸ Subgroup.subset_closure (.inl (.inr rfl))
        by_cases h3 : j.1 = 3
        · rw [show j = ⟨3, by omega⟩ from Fin.ext h3, show ψ (demushkinGen p q g ⟨3, by omega⟩) =
            ψ (demushkinGen p q g ⟨3, by omega⟩ * (demushkinGen p q g ⟨1, by omega⟩ ^ m)⁻¹) * a1 ^ m
            by simp only [map_mul, map_inv, map_pow, inv_mul_cancel_right, a1]]
          exact mul_mem (Subgroup.subset_closure (.inr (hψk _ (by change φ _ = 1; simp [hφg, im]))))
            (pow_mem (Subgroup.subset_closure (.inl (.inr rfl))) m)
        exact Subgroup.subset_closure (.inr (hec j h0 h1 h3))) (by simp only [map_one, one_mem])
        (fun _ _ a b => by simpa using mul_mem a b) (fun _ a => by simpa using inv_mem a)
    obtain ⟨u, hu⟩ := hψs (1, 0, 0); obtain ⟨v, hv⟩ := hψs (0, 1, 0)
    have hc : Commute (ψ u) (ψ v) := closure_induction (fun x hx => closure_induction
      (by rintro y ((rfl | rfl) | hy) <;> rcases hx with (rfl | rfl) | hx <;>
            first | exact .refl _ | exact h01 | exact h01.symm | exact hz hx _
                  | exact (hz hy _).symm) (.one_right x) (fun _ _ _ _ => .mul_right)
      (fun _ _ => .inv_right) (hm v)) (.one_left _) (fun _ _ _ _ => .mul_left)
      (fun _ _ => .inv_left) (hm u)
    rw [hu, hv] at hc; exact absurd (congrArg (fun t : HeisenbergFp p => t.2.2) hc.eq)
      (by change (0 : ZMod p) + 0 + 1 * 1 ≠ 0 + 0 + 0 * 0; simp)
  set u := dualizingUnit p q
  have hqk : (q : ℤ_[p]) ^ k = (p : ℤ_[p]) ^ (s * k) := by rw [hqd, Nat.cast_pow, ← pow_mul]
  obtain ⟨t, ht⟩ : (p : ℤ_[p]) ^ (s * k + 1) ∣ (u.1 ^ m - (1 + (p : ℤ_[p]) ^ (s * k) * u.1)) := by
    have h := x98 p hodd hs (s * (k - 1)) u.1
    rwa [← x07 p s, show p ^ (s * (k - 1)) = m by simp only [pow_mul, m, q],
      show s + s * (k - 1) = s * k by rw [← mul_one_add, Nat.add_sub_of_le hk]] at h
  have hdv : (q : ℤ_[p]) ^ k ∣ (1 - u.1 ^ m) :=
    ⟨-u.1 - p * t, by rw [hqk]; rw [pow_succ] at ht; linear_combination -ht⟩
  have hnd : ¬ ((p : ℤ_[p]) * (q : ℤ_[p]) ^ k) ∣ (1 - u.1 ^ m) := fun ⟨c, hc⟩ => by
    rw [hqk] at hc; rw [pow_succ'] at ht
    have hd : (p : ℤ_[p]) ∣ u.1 := ⟨-(t + c), by
      linear_combination (mul_eq_zero.mp (show (p : ℤ_[p]) ^ (s * k) * (u.1 + p * (t + c)) = 0 by
        linear_combination -ht - hc)).resolve_left
        (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))⟩
    have : Fact (1 < p ^ 1) := ⟨by simpa only [pow_one] using hp.out.one_lt⟩
    exact one_ne_zero (map_one (PadicInt.toZModPow (p := p) 1) ▸ (pr_05 1 (1 : ℤ_[p])).mpr
      (by simpa only [pow_one] using q16 p q ▸ dvd_mul_of_dvd_right hd _))
  have hdg a : demushkinMk p q 1 (freeProPGen p 2 a) = demushkinGen p q 1 a := rfl
  let g3 := demushkinGen p q g ⟨3, by omega⟩
  have h3 : (dualizingChar p q g g3).1 - (dualizingChar p q 1 (π g3)).1 = 1 - u.1 ^ m := by
    change _ - (dualizingChar p q 1 (φ _)).1 = _
    simp [g3, dCh_g, hφg, im, hdg, q30]; rfl
  let red : OnePlusQ p q →* Units (ZMod (p ^ (s * k))) :=
    (Units.map (PadicInt.toZModPow (s * k)).toMonoidHom).comp
      { toFun := fun v => ⟨v.1, v⁻¹.1, congrArg (·.1) (mul_inv_cancel v),
          congrArg (·.1) (inv_mul_cancel v)⟩
        map_one' := Units.ext rfl, map_mul' := fun _ _ => Units.ext rfl }
  have hred v w : red v = red w ↔ (q : ℤ_[p]) ^ k ∣ (v.1 - w.1) := by
    rw [Units.ext_iff, hqk, ← pr_05, map_sub, sub_eq_zero]; rfl
  have hχc z : (q : ℤ_[p]) ^ k ∣ ((dualizingChar p q g z).1 - (dualizingChar p q 1 (π z)).1) :=
    (hred _ _).mp (q22 (P := fun z => red (dualizingChar p q g z) =
        red (dualizingChar p q 1 (π z)))
      ((Set.ext fun _ => (hred _ _).trans (hqk ▸ q13 p (s * k) _)).symm ▸
        isClosed_le
          (continuous_norm.comp ((continuous_subtype_val.comp (dCh_c p q g)).sub
            (continuous_subtype_val.comp ((dCh_c p q 1).comp hπc)))) continuous_const)
      (fun j => (hred _ _).mpr (by
        by_cases h : j.1 = 3; · exact (Fin.ext h : j = ⟨3, by omega⟩) ▸ h3.symm ▸ hdv
        change _ ∣ (_ - (dualizingChar p q 1 (φ _)).1); rw [dCh_g, hφg]
        by_cases h0 : j.1 = 0; · simp [im, h0, hdg, dCh_g]
        by_cases h1 : j.1 = 1; · simp [im, h1, hdg, dCh_g]
        simp [im, h, h0, h1])) (by simp)
      (fun _ _ a b => by simp [map_mul, a, b]) (fun _ a => by simp [map_inv, a]) z)
  refine ⟨π, hπc, hπs, hno, ((normal_gen_demushkin_kernel_dichotomy p q hodd hg π hπc hπs).2.2).mpr
    hno, hχc, ⟨g3, h3.symm ▸ hnd⟩, fun hex => hnd ?_⟩
  have h0 : (dualizingChar p q g g3).1 - (dualizingChar p q 1 (π g3)).1 = 0 := sub_eq_zero.mpr
    (congrArg (·.1) (DFunLike.congr_fun
      ((equivariant_demushkin_basis_iff p hodd hs hg π hπc hπs).mp hex).2 g3))
  rw [← h3, h0]
  exact dvd_zero _
private lemma x7b (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) {s : ℕ} (hs : 1 ≤ s)
    [Fact (p ∣ p ^ s)] :
    ∃ lg : ℕ → OnePlusQ p (p ^ s) → ℕ, (∀ m u, lg m u < p ^ m) ∧
      (∀ m u, (p : ℤ_[p]) ^ (s + m) ∣ ((dualizingUnit p (p ^ s)).1 ^ lg m u - u.1)) ∧
      (∀ m a b, (p : ℤ_[p]) ^ (s + m) ∣
        ((dualizingUnit p (p ^ s)).1 ^ a - (dualizingUnit p (p ^ s)).1 ^ b) →
        a ≡ b [MOD p ^ m]) := by
  set u0 := (dualizingUnit p (p ^ s)).1
  have hui : (1 - (p : ℤ_[p]) ^ s) * u0 = 1 := by simpa only [Nat.cast_pow] using q16 p (p ^ s)
  have hbin {n} (hn : 1 ≤ n) (v : ℤ_[p]) (c : ℕ) : (p : ℤ_[p]) ^ (n + 1) ∣
      ((1 + (p : ℤ_[p]) ^ n * v) ^ c - (1 + c * (p : ℤ_[p]) ^ n * v)) := by
    induction c with
    | zero => simp
    | succ d ih =>
      obtain ⟨w, hw⟩ := ih
      have e : (p : ℤ_[p]) ^ n * p ^ n = p ^ (n + 1) * p ^ (n - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      exact ⟨w * (1 + p ^ n * v) + d * v ^ 2 * p ^ (n - 1), by
        rw [pow_succ, eq_add_of_sub_eq hw]; push_cast; linear_combination (d : ℤ_[p]) * v ^ 2 * e⟩
  have hun (m a b) (h : (p : ℤ_[p]) ^ (s + m) ∣ (u0 ^ a - u0 ^ b)) : a ≡ b [MOD p ^ m] := by
    have sub {x y} (hle : y ≤ x) : (p : ℤ_[p]) ^ (s + m) ∣ (u0 ^ x - u0 ^ y) → p ^ m ∣ x - y := by
      rintro ⟨c, hc⟩; rcases eq_or_ne (x - y) 0 with h0 | h0; · exact h0 ▸ dvd_zero _
      have hi : (1 - (p : ℤ_[p]) ^ s) ^ y * u0 ^ y = 1 := by rw [← mul_pow, hui, one_pow]
      have hd : (p : ℤ_[p]) ^ (s + m) ∣ (u0 ^ (x - y) - 1) := ⟨(1 - p ^ s) ^ y * c, by
        rw [show u0 ^ x = u0 ^ y * u0 ^ (x - y) by rw [← pow_add, Nat.add_sub_cancel' hle]] at hc
        linear_combination (1 - (p : ℤ_[p]) ^ s) ^ y * hc - (u0 ^ (x - y) - 1) * hi⟩
      set r := padicValNat p (x - y); obtain ⟨e, he⟩ : p ^ r ∣ x - y := pow_padicValNat_dvd
      by_contra hnm
      have hrm : r < m := Nat.lt_of_not_ge fun h => hnm (dvd_trans (pow_dvd_pow p h) ⟨e, he⟩)
      obtain ⟨t, ht⟩ := x98 p hodd hs r u0
      rw [← x07 p s, pow_succ] at ht
      obtain ⟨w, hw⟩ := hbin (n := s + r) (by omega) (u0 + p * t) e
      obtain ⟨k, hk⟩ := dvd_trans (pow_dvd_pow _ (show s + r + 1 ≤ s + m by omega)) hd
      rw [he, pow_mul, show u0 ^ p ^ r = 1 + (p : ℤ_[p]) ^ (s + r) * (u0 + p * t) by
        linear_combination ht, eq_add_of_sub_eq hw, pow_succ] at hk
      have h1 : (p : ℤ_[p]) ∣ (e : ℤ_[p]) * u0 := ⟨k - w - e * t, by
        linear_combination (mul_eq_zero.mp (show (p : ℤ_[p]) ^ (s + r) *
          (e * u0 + p * (e * t + w - k)) = 0 by linear_combination hk)).resolve_left
          (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))⟩
      have hed : (p : ℤ_[p]) ∣ (e : ℤ_[p]) := by
        convert dvd_mul_of_dvd_left h1 (1 - p ^ s) using 1; linear_combination -(e : ℤ_[p]) * hui
      have : NeZero (p ^ 1) := ⟨by simpa only [pow_one, ne_eq] using hp.out.ne_zero⟩
      have hpe : p ∣ e := by
        simpa [ZMod.natCast_eq_zero_iff] using (pr_05 1 (e : ℤ_[p])).mpr (by simpa using hed)
      exact Nat.not_succ_le_self r ((padicValNat_dvd_iff_le h0).mp (he ▸ mul_dvd_mul_left _ hpe))
    exact (le_total b a).elim (fun l => ((Nat.modEq_iff_dvd' l).mpr (sub l h)).symm)
      fun l => (Nat.modEq_iff_dvd' l).mpr (sub l (by simpa only [neg_sub] using dvd_neg.mpr h))
  have hex (m) (u : OnePlusQ p (p ^ s)) : ∃ b < p ^ m, (p : ℤ_[p]) ^ (s + m) ∣ (u0 ^ b - u.1) := by
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    have : NeZero (p ^ (s + m)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    let g : ZMod (p ^ m) → ZMod (p ^ (s + m)) := fun k => 1 + ((p ^ s * k.val : ℕ) : _)
    have hmem (v : OnePlusQ p (p ^ s)) : PadicInt.toZModPow (s + m) v.1 ∈ Set.range g := by
      obtain ⟨z, hz⟩ := v.2; refine ⟨PadicInt.toZModPow m z, (eq_of_sub_eq_zero ?_).symm⟩
      rw [show g (PadicInt.toZModPow m z) = PadicInt.toZModPow (s + m) (1 + (p : ℤ_[p]) ^ s *
        ((PadicInt.toZModPow m z).val : ℤ_[p])) by
          dsimp [g]; rw [map_add, map_one, map_mul, map_pow, map_natCast, map_natCast]
          push_cast; rfl, ← map_sub, pr_05, pow_add,
        show v.1 - _ = (p : ℤ_[p]) ^ s * (z - (PadicInt.toZModPow m z).val) by
          push_cast at hz; linear_combination hz]
      exact mul_dvd_mul_left _ ((pr_05 m _).mp (by simp))
    have hgi : Function.Injective g := fun a b h => by
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ZMod.natCast_eq_natCast_iff]
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos s)
        (by simpa [Nat.ModEq, pow_add, Nat.mul_mod_mul_left] using
          (ZMod.natCast_eq_natCast_iff (p ^ s * a.val) (p ^ s * b.val) _).mp (add_left_cancel h))
    let f : ZMod (p ^ m) → Set.range g := fun b => ⟨PadicInt.toZModPow (s + m) (u0 ^ b.val), by
      simpa only [map_pow, Set.mem_range, q30] using hmem (dualizingUnit p (p ^ s) ^ b.val)⟩
    have hfi : Function.Injective f := fun a b h => by
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ZMod.natCast_eq_natCast_iff]
      exact hun m _ _ ((pr_05 _ _).mp (by
          simpa only [map_sub, map_pow, sub_eq_zero, f] using congrArg (·.1) h))
    obtain ⟨b, hb⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfi, Fintype.card_of_bijective (Equiv.ofInjective g hgi).bijective⟩).2 ⟨_, hmem u⟩
    exact ⟨b.val, b.val_lt,
      (pr_05 _ _).mp (by simpa only [map_sub, map_pow, sub_eq_zero, f] using congrArg (·.1) hb)⟩
  exact ⟨fun m u => (hex m u).choose, fun m u => (hex m u).choose_spec.1,
    fun m u => (hex m u).choose_spec.2, hun⟩
private noncomputable def x60 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) {s : ℕ}
    (hs : 1 ≤ s) [Fact (p ∣ p ^ s)] : {e : DemushkinGroup p (p ^ s) 1 ≃ₜ* ZpSemidirect p (p ^ s) //
      ∀ x, (e x).2 = dualizingChar p (p ^ s) 1 x} := by
  let q := p ^ s; let u0 : OnePlusQ p q := dualizingUnit p q
  let g1 : ZpSemidirect p q := (1, 1); let g2 : ZpSemidirect p q := (0, u0)
  let dlg := x7b p hodd hs; let lg := dlg.choose
  have hlt := dlg.choose_spec.1; have hls := dlg.choose_spec.2.1; have hlun := dlg.choose_spec.2.2
  have hlm (m u v) : lg m u + lg m v ≡ lg m (u * v) [MOD p ^ m] := hlun m _ _ (by
    convert dvd_sub (dvd_add (dvd_mul_of_dvd_left (hls m u) (u0.1 ^ lg m v))
      (dvd_mul_of_dvd_right (hls m v) u.1)) (hls m (u * v)) using 1
    change u0.1 ^ _ - _ = _ - (_ - u.1 * v.1); rw [pow_add]; ring)
  let χ := (dualizingChar p q 1).comp (demushkinMk p q 1)
  have hχc : Continuous χ := (dCh_c p q 1).comp (dMk_c p q 1)
  obtain ⟨hdc, hd1, hdg, hdm⟩ := fD_pr χ hχc 0
  have _ := instT2ZpSemidirect p q
  let φF : FreeProP p (2 * 1) →* ZpSemidirect p q :=
    { toFun := fun x => (q01 χ 0 x, χ x), map_one' := Prod.ext hd1 (map_one χ)
      map_mul' := fun x y => Prod.ext (hdm x y) (map_mul χ x y) }
  have hφ0 : φF (freeProPGen p (2 * 1) 0) = g1 :=
    Prod.ext (by change q01 χ 0 _ = 1; rw [hdg, if_pos rfl]) (dCh_g p q 1 0)
  have hφ1 : φF (freeProPGen p (2 * 1) 1) = g2 := Prod.ext
    (by change q01 χ 0 _ = 0; rw [hdg, if_neg (by intro h; cases h)]) (dCh_g p q 1 1)
  have hφr : φF (freeProPOf p (2 * 1) (demushkinWord q 1)) = 1 :=
    Prod.ext ((x27 (g := 1) le_rfl hχc).mpr
      (dCh_g p q 1) 0)
      (by change dualizingChar p q 1 (demushkinMk p q 1 _) = 1
          rw [show demushkinMk p q 1 _ = 1 from
            (eq_one_iff _).mpr (_root_.subset_closure (subset_normalClosure rfl)), map_one])
  have hφc : Continuous φF := hdc.prodMk hχc
  let φ := pr_02 (p := p) (q := q) (g := 1) φF hφc hφr
  have hcφ : Continuous φ := pr_19 (p := p) (q := q) (g := 1) φF hφc hφr
  have hsφ : Function.Surjective φ := fun x => by
    have hcl := (isCompact_range hcφ).isClosed.closure_eq
    rw [← MonoidHom.mem_range, ← SetLike.mem_coe, show (φ.range : Set _) = Set.range φ from rfl,
      ← hcl, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hε
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
    let a := (PadicInt.toZModPow m x.1).val; let b := lg m x.2
    have hp1 (n : ℕ) : g1 ^ n = ((n : ℤ_[p]), 1) := by
      induction n with
      | zero => exact Prod.ext Nat.cast_zero.symm rfl
      | succ n ih =>
        rw [pow_succ, ih]
        exact Prod.ext (by change (n : ℤ_[p]) + 1 * 1 = _; rw [mul_one, Nat.cast_succ]) (one_mul 1)
    have hp2 (n : ℕ) : g2 ^ n = (0, u0 ^ n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, ih]
        exact Prod.ext (by change (0 : ℤ_[p]) + _ * 0 = 0; rw [mul_zero, add_zero]) rfl
    have h1m : g1 ∈ φ.range := ⟨demushkinGen p q 1 0, hφ0⟩
    have h2m : g2 ∈ φ.range := ⟨demushkinGen p q 1 1, hφ1⟩
    refine ⟨g1 ^ a * g2 ^ b, mul_mem (pow_mem h1m a) (pow_mem h2m b), lt_of_le_of_lt ?_ hm⟩
    rw [show g1 ^ a * g2 ^ b = ((a : ℤ_[p]), u0 ^ b) by
      rw [hp1, hp2]; exact Prod.ext (by change (a : ℤ_[p]) + 1 * 0 = _; rw [mul_zero, add_zero])
        (one_mul _)]
    refine max_le ((q13 p m (x.1 - a)).mp ((pr_05 m _).mp
      (by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]))) ?_
    change ‖x.2.1 - (u0 ^ b).1‖ ≤ _; rw [q30]
    exact (q13 p m _).mp
      (by rw [← neg_sub]; exact dvd_neg.mpr (dvd_trans (pow_dvd_pow _ (Nat.le_add_left m s))
        (hls m x.2)))
  have hiφ : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff_forall]; intro z hz; by_contra hne
    obtain ⟨w, rfl⟩ := dMk_s p q 1 z; let R := demushkinRelSub p q 1
    have hrc : IsClosed (R : Set (FreeProP p (2 * 1))) := isClosed_closure
    obtain ⟨k, hk⟩ := pr_08 (((continuous_const.mul continuous_inv).isOpen_preimage _
      hrc.isOpen_compl).mem_nhds (by simpa using fun h => hne ((eq_one_iff w).mpr h)))
    let K := (fpPrj p (2 * 1) k).ker; let N := R ⊔ K
    have hR : R.Normal := instNormalDemushkinRelSub p q 1
    have : N.Normal := @Subgroup.sup_normal _ _ _ _ hR (fpPrj p (2 * 1) k).normal_ker
    have hwN : w ∉ N := fun h => by
      obtain ⟨v, hv, hr⟩ : ∃ v ∈ K, w * v⁻¹ ∈ R := closure_induction
        (p := fun u _ => ∃ v ∈ K, u * v⁻¹ ∈ R)
        (fun x hx => hx.elim
          (fun hr => ⟨1, one_mem _, by simpa using hr⟩)
          fun hv => ⟨x, hv, (mul_inv_cancel x).symm ▸ R.one_mem⟩)
        ⟨1, one_mem _, (mul_inv_cancel (1 : FreeProP p (2 * 1))).symm ▸ R.one_mem⟩
        (by rintro a b _ _ ⟨v1, k1, h1⟩ ⟨v2, k2, h2⟩; exact ⟨v1 * v2, mul_mem k1 k2, by
              simpa only [mul_assoc, mul_inv_rev, inv_mul_cancel_left] using
                mul_mem h1 (hR.conj_mem _ h2 v1)⟩)
        (by rintro a _ ⟨v, kv, hv⟩; exact ⟨v⁻¹, inv_mem kv, by
              simpa only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left] using
                hR.conj_mem _ (inv_mem hv) v⁻¹⟩)
        (show w ∈ Subgroup.closure ((R : Set _) ∪ K) by rwa [← sup_eq_closure])
      exact hk hv hr
    let Q := FreeProP p 2 ⧸ N
    let eK := quotientKerEquivOfSurjective _ (w19 p (2 * 1) k)
    obtain ⟨r, hr⟩ : ∃ r, Nat.card (FreePQuot p 2 k) = p ^ r := by
      simpa only [pow_one] using x24 p (s := 1) le_rfl 2 k
    obtain ⟨M, _, hQM⟩ := (Nat.dvd_prime_pow hp.out).mp (hr ▸ card_dvd_of_surjective
      ((QuotientGroup.lift K (mk' N) fun _ h => (eq_one_iff _).mpr (mem_sup_right h)).comp
        eK.symm.toMonoidHom) fun q0 => by
        obtain ⟨u, rfl⟩ := mk_surjective q0; exact ⟨eK u, by simp; rfl⟩)
    have : Finite Q := Nat.finite_of_card_ne_zero (hQM ▸ pow_ne_zero M hp.out.ne_zero)
    have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.out.ne_zero⟩
    let _ := Fintype.ofFinite Q
    have hQe (a : Q) : a ^ p ^ M = 1 := by
      rw [← hQM, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hmp (y : Q) {a b} (h : a ≡ b [MOD p ^ M]) : y ^ a = y ^ b := by
      rw [← Nat.div_add_mod a (p ^ M), ← Nat.div_add_mod b (p ^ M), (h : a % _ = _)]
      simp only [pow_add, pow_mul, hQe, one_pow, one_mul]
    let πQ : DemushkinGroup p q 1 →* Q :=
      QuotientGroup.lift _ (mk' N) fun _ h => (eq_one_iff _).mpr (mem_sup_left h)
    let _ : TopologicalSpace Q := ⊥; have _ : DiscreteTopology Q := ⟨rfl⟩
    have hπQc : Continuous πQ := continuous_coinduced_dom.mpr (continuous_iff_continuousAt.mpr
      fun u => tendsto_nhds_of_eventually_eq (Filter.mem_of_superset
        (((isOpen_discrete ({u.1 k} : Set _)).preimage (fpP_c p 2 k)).mem_nhds rfl)
        fun v (hv : v.1 k = u.1 k) => QuotientGroup.eq.mpr
          (mem_sup_right (by change (v.1 k)⁻¹ * u.1 k = 1; rw [hv, inv_mul_cancel]))))
    let y0 := πQ (demushkinGen p q 1 0); let y1 := πQ (demushkinGen p q 1 1)
    let vM := (PadicInt.toZModPow M (1 - (q : ℤ_[p]))).val
    let uM := (PadicInt.toZModPow M u0.1).val
    have hcj : y1 * y0 * y1⁻¹ = y0 ^ uM := by
      have hc1 : y1⁻¹ * y0 * y1 = y0 ^ vM := mul_left_cancel (a := y0 ^ (q - 1)) (by
        have hrel : y0 ^ q * (y0⁻¹ * y1⁻¹ * y0 * y1) = 1 := by
          simpa [demushkinRelator, commPairProd, groupComm, y0, y1] using
            congrArg πQ (dG_rl p q (g := 1) le_rfl)
        rw [show q = q - 1 + 1 by have := pow_pos hp.out.pos s; omega, pow_succ] at hrel
        rw [show y0 ^ (q - 1) * (y1⁻¹ * y0 * y1) = 1 by
          simpa only [mul_assoc,
            mul_inv_cancel_left] using hrel, ← pow_add,
            hmp y0 (b := 0) ((ZMod.natCast_eq_natCast_iff _ 0 _).mp (by
            have h1 : 1 ≤ q := pow_pos hp.out.pos s; simp [vM, Nat.cast_sub h1])), pow_zero])
      have h1 : y1⁻¹ * y0 ^ uM * y1 = y0 := by
        rw [show y1⁻¹ * y0 ^ uM * y1 = (y1⁻¹ * y0 * y1) ^ uM by
            have c := map_pow (MulAut.conj y1⁻¹) y0 uM
            change y1⁻¹ * y0 ^ uM * (y1⁻¹)⁻¹ = (y1⁻¹ * y0 * (y1⁻¹)⁻¹) ^ uM at c
            rwa [inv_inv] at c,
          hc1, ← pow_mul,
          hmp y0 (b := 1) ((ZMod.natCast_eq_natCast_iff _ 1 _).mp (by
            simpa [vM, uM] using congrArg (PadicInt.toZModPow M) (q16 p q))), pow_one]
      conv_lhs => rw [← h1]; simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
    have hcjb b a : y1 ^ b * y0 ^ a * (y1 ^ b)⁻¹ = y0 ^ (a * uM ^ b) := by
      induction b with
      | zero => simp only [pow_zero, one_mul, inv_one, mul_one]
      | succ b ih =>
        rw [pow_succ', show (y1 * y1 ^ b)⁻¹ = _ from @mul_inv_rev Q _ y1 (y1 ^ b),
          show y1 * y1 ^ b * y0 ^ a * ((y1 ^ b)⁻¹ * y1⁻¹) = y1 * (y1 ^ b * y0 ^ a * (y1 ^ b)⁻¹) *
            y1⁻¹ by simp only [mul_assoc], ih,
          show y1 * y0 ^ _ * y1⁻¹ = (y1 * y0 * y1⁻¹) ^ _ from map_pow (MulAut.conj y1) y0 _,
          hcj, ← pow_mul, pow_succ', mul_left_comm]
    let ψ : ZpSemidirect p q →* Q := MonoidHom.mk'
      (fun x => y0 ^ (PadicInt.toZModPow M x.1).val * y1 ^ lg M x.2) fun a b => by
        let c := (PadicInt.toZModPow M a.1).val + (PadicInt.toZModPow M b.1).val * uM ^ lg M a.2
        refine (congrArg₂ (· * ·) (hmp y0 ((ZMod.natCast_eq_natCast_iff _ c _).mp ?_))
          (hmp y1 (hlm M a.2 b.2)).symm).trans ?_
        · have e : PadicInt.toZModPow M u0.1 ^ lg M a.2 = PadicInt.toZModPow M a.2.1 :=
            sub_eq_zero.mp (by
              rw [← map_pow, ← map_sub]
              exact (pr_05 M _).mpr (dvd_trans (pow_dvd_pow _ (by omega)) (hls M a.2)))
          change ((PadicInt.toZModPow M (a.1 + a.2.1 * b.1)).val : ZMod (p ^ M)) = _
          simp [c, uM, ← e, mul_comm]
        · dsimp only [c]; symm; rw [mul_assoc, ← mul_assoc (y1 ^ lg M a.2),
            show y1 ^ lg M a.2 * y0 ^ (PadicInt.toZModPow M b.1).val =
              y0 ^ ((PadicInt.toZModPow M b.1).val * uM ^ lg M a.2) * y1 ^ lg M a.2 by
                rw [← hcjb, inv_mul_cancel_right]]; simp only [pow_add, mul_assoc]
    have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun x =>
      tendsto_nhds_of_eventually_eq (Metric.eventually_nhds_iff.mpr
        ⟨(p : ℝ) ^ (-(↑(s + M) : ℤ)), zpow_pos (by exact_mod_cast hp.out.pos) _,
         fun v (h : max ‖v.1 - x.1‖ ‖v.2.1 - x.2.1‖ < _) => congrArg₂ (· * ·)
          (by rw [sub_eq_zero.mp (show PadicInt.toZModPow M v.1 - _ = 0 by
                rw [← map_sub, pr_05]; exact dvd_trans (pow_dvd_pow _ (by omega))
                  ((q13 p (s + M) _).mpr ((le_max_left ..).trans h.le)))])
          (hmp y1 (hlun M _ _ (by
            have d2 := (q13 p (s + M) (v.2.1 - x.2.1)).mpr
              ((le_max_right ..).trans h.le)
            convert dvd_add (dvd_sub (hls M v.2) (hls M x.2)) d2 using 1; ring)))⟩)
    have hcp : ∀ t, ψ (φ t) = πQ t := q22 (isClosed_eq (hψc.comp hcφ) hπQc)
      (fun j => by
        fin_cases j
        · rw [show φ _ = g1 from hφ0]
          change y0 ^ (PadicInt.toZModPow M (1 : ℤ_[p])).val * y1 ^ lg M 1 = y0
          have h10 : lg M 1 = 0 := by
            have d : (p : ℤ_[p]) ^ (s + M) ∣ (u0.1 ^ lg M 1 - u0.1 ^ 0) := by
              rw [pow_zero]; exact hls M 1
            exact (Nat.mod_eq_of_lt (hlt M 1)).symm.trans (hlun M (lg M 1) 0 d)
          rw [h10, pow_zero, mul_one]
          simpa using hmp y0 ((ZMod.natCast_eq_natCast_iff _ 1 (p ^ M)).mp (by simp))
        · rw [show φ _ = g2 from hφ1]
          change y0 ^ (PadicInt.toZModPow M (0 : ℤ_[p])).val * y1 ^ lg M u0 = y1
          simpa using hmp y1 (hlun M _ 1 (by simpa using hls M u0)))
      (by rw [map_one, map_one, map_one])
      (fun _ _ a b => by rw [map_mul, map_mul, map_mul, a, b])
      (fun _ a => by rw [map_inv, map_inv, map_inv, a])
    exact hwN ((eq_one_iff _).mp (show πQ (demushkinMk p q 1 w) = 1 by rw [← hcp, hz, map_one]))
  let hm := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hiφ, hsφ⟩) hcφ
  exact ⟨{ MulEquiv.ofBijective φ ⟨hiφ, hsφ⟩ with
           continuous_toFun := hm.continuous, continuous_invFun := hm.continuous_invFun },
    fun x => by obtain ⟨w, rfl⟩ := dMk_s p q 1 x; rfl⟩

/-- Rank-`2` Demushkin structure of `Gal(K(ζ_{p^∞}, ϖ^{1/p^∞})/K)` with cyclotomic alignment. -/
theorem kummer_galois_iso_demushkin2 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ∃ (_ : Fact (p ∣ pPowerRootsCard p K))
      (ιH : (kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) ≃ₜ*
        DemushkinGroup p (pPowerRootsCard p K) 1),
      ∀ (σ : kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) (m : ℕ) (η : kummerExt p K ϖ), η ^ (p ^ m) = 1 →
          ∃ u : ℕ, (p : ℤ_[p]) ^ m ∣
              ((dualizingChar p (pPowerRootsCard p K) 1 (ιH σ)).1 - (u : ℤ_[p])) ∧
            σ η = η ^ u := by
  obtain ⟨s, hs, hqe, hqf, _, _, _, _, iso, _, hc⟩ := x4d p hodd K hq hϖ
  let ep : {e : DemushkinGroup p (pPowerRootsCard p K) 1 ≃ₜ* ZpSemidirect p (pPowerRootsCard p K) //
      ∀ x, (e x).2 = dualizingChar p (pPowerRootsCard p K) 1 x} := by
    generalize pPowerRootsCard p K = q at hqe hqf ⊢; subst hqe; exact x60 p hodd hs
  exact ⟨hqf, iso.trans ep.1.symm, fun σ m η h => let ⟨u, d, a⟩ := hc m σ η h
    ⟨u, by change _ ∣ ((dualizingChar p _ 1 (ep.1.symm _)).1 - _); rwa [← ep.2,
      ep.1.apply_symm_apply], a⟩⟩
private lemma q32 {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {M : IntermediateField K Ω}
    [IsGalois K M] (V : Subgroup (M ≃ₐ[K] M)) [hV : V.Normal] (ho : IsOpen (V : Set (M ≃ₐ[K] M))) :
    FiniteDimensional K (fixedField V) ∧ Normal K (fixedField V) ∧
      FiniteDimensional K ((fixedField V).map M.val) ∧ Normal K ((fixedField V).map M.val) ∧
      (fixedField V).fixingSubgroup = V := by
  have hfx := InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen ho⟩
  have : IsGalois K (fixedField V) := (InfiniteGalois.normal_iff_isGalois _).mp (hfx.symm ▸ hV)
  have : FiniteDimensional K (fixedField V) :=
    (InfiniteGalois.isOpen_iff_finite _).mp (hfx.symm ▸ ho)
  let e := (fixedField V).equivMap M.val
  exact ⟨inferInstance, inferInstance, Module.Finite.equiv e.toLinearEquiv, .of_algEquiv e, hfx⟩
private lemma s7_tKer {p q g : ℕ} [Fact p.Prime] [Fact (p ∣ q)] (hg : 2 ≤ g)
    (π : DemushkinGroup p q g →* DemushkinGroup p q 1) (hπc : Continuous π) (x : Fin (2 * g) →
      DemushkinGroup p q g) (hxt : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤)
    (hxr : demushkinRelator q (2 * g - 2) (fun i => x (i.cast (by omega))) = 1) (hx0 :
      π (x ⟨0, by omega⟩) = demushkinGen p q 1 0) (hx1 : π (x ⟨1, by omega⟩) = demushkinGen p q 1 1)
    (hxk : ∀ j : Fin (2 * g), 2 ≤ j.1 → π (x j) = 1) : (((Subgroup.normalClosure (Set.range fun
      i : Fin (2 * g - 2) => x ⟨i.1 + 2, by omega⟩)).topologicalClosure : Subgroup _) : Set _) =
      (π.ker : Set (DemushkinGroup p q g)) := by
  have h0g : 0 < 2 * g := (by omega); have h1g : 1 < 2 * g := by omega
  let N := (Subgroup.normalClosure (Set.range fun i : Fin (2 * g - 2) =>
    x ⟨i.1 + 2, by omega⟩)).topologicalClosure
  have : N.Normal := is_normal_topologicalClosure _
  have : IsClosed (N : Set (DemushkinGroup p q g)) := isClosed_topologicalClosure _
  have hle : N ≤ π.ker := closure_minimal (normalClosure_le_normal (by
    rintro _ ⟨i, rfl⟩; exact hxk _ (by dsimp; omega))) (isClosed_singleton.preimage hπc)
  refine Set.Subset.antisymm hle fun z hz => ?_
  obtain ⟨w0, hw0⟩ := dMk_s p q g (x ⟨0, h0g⟩); obtain ⟨w1, hw1⟩ := dMk_s p q g (x ⟨1, h1g⟩)
  let ψ := (mk' N).comp ((demushkinMk p q g).comp (fpLft ![w0, w1]))
  have hψc : Continuous ψ := continuous_quot_mk.comp ((dMk_c p q g).comp (fpL_c _))
  have ht (j : Fin (2 * g)) (hj : 2 ≤ j.1) : mk' N (x j) = 1 := (eq_one_iff _).mpr
    (_root_.subset_closure (subset_normalClosure
      ⟨⟨j.1 - 2, by omega⟩, congrArg x (Fin.ext (by dsimp; omega))⟩))
  have hψ (j : Fin 2) : ψ (freeProPGen p 2 j) = mk' N (x ⟨j.1, by omega⟩) := by
    fin_cases j <;> simp [ψ, fpL_g, hw0, hw1]
  have hrl : ψ (freeProPOf p 2 (demushkinWord q 1)) = 1 :=
    (mDW_r q (g := 1) le_rfl (ψ.comp (freeProPOf p 2))).trans (by
      change ψ (freeProPGen p 2 0) ^ q * (1 * groupComm (ψ (freeProPGen p 2 0))
        (ψ (freeProPGen p 2 1))) = 1; rw [one_mul, hψ 0, hψ 1]
      exact (q31 (mk' N) (by omega) x fun r _ _ => by
        rw [ht ⟨2 * r, by omega⟩ (by dsimp; omega)]; simp [groupComm]).symm.trans
        ((congrArg (mk' N) hxr).trans (map_one _)))
  let σ := pr_02 (p := p) (q := q) (g := 1) ψ hψc hrl; let πb := QuotientGroup.lift N π hle
  have hσc : Continuous σ := pr_19 (p := p) (q := q) (g := 1) ψ hψc hrl
  have hrt : ∀ a, πb (σ a) = a := q22 (P := fun a => πb (σ a) = a)
    (isClosed_eq ((continuous_coinduced_dom.mpr hπc : Continuous πb).comp hσc) continuous_id)
    (fun j => by fin_cases j <;> [exact (congrArg πb (hψ 0)).trans hx0;
      exact (congrArg πb (hψ 1)).trans hx1])
    (by simp) (fun _ _ a b => by simp [a, b]) (fun _ a => by simp [a])
  obtain ⟨a, ha⟩ : mk' N z ∈ σ.range := closure_minimal (fun _ =>
    closure_induction (p := fun u _ => mk' N u ∈ σ.range) (by
      rintro _ ⟨j, rfl⟩; rcases lt_or_ge j.1 2 with hl | hl
      · exact ⟨demushkinGen p q 1 ⟨j.1, hl⟩, hψ ⟨j.1, hl⟩⟩
      · exact ⟨1, (map_one σ).trans (ht j hl).symm⟩) (by simp only [mk'_apply, mk_one, one_mem])
      (fun _ _ _ _ a b => by simpa only [mk'_apply, mk_mul, MonoidHom.mem_range] using mul_mem a b)
      (fun _ _ a => by simpa using inv_mem a))
    ((isCompact_range hσc).isClosed.preimage continuous_quot_mk)
    (show z ∈ (Subgroup.closure (Set.range x)).topologicalClosure from hxt.symm ▸ trivial)
  have ha1 : a = 1 := (hrt a).symm.trans (by rw [ha]; exact hz)
  exact (eq_one_iff _).mp (ha.symm.trans (ha1 ▸ map_one σ))
private lemma x91b (p : ℕ) [Fact p.Prime] (ho : Odd p) {s : ℕ} (hs : 1 ≤ s) {K Ω : Type*}
    [Field K] [Field Ω] [Algebra K Ω] {Ki : IntermediateField K Ω} [IsGalois K Ki] {q : ℕ}
    [Fact (p ∣ q)] (hqe : q = p ^ s) (i : (Ki ≃ₐ[K] Ki) ≃ₜ* ZpSemidirect p q)
    (F : IntermediateField K Ki) [FiniteDimensional K F] [Normal K F]
    (he : ∀ τ : F ≃ₐ[K] F, τ ^ p = 1) : Nat.card (F ≃ₐ[K] F) ≤ p ^ 2 := by
  subst hqe; let φ := (AlgEquiv.restrictNormalHom F).comp i.symm.toMulEquiv.toMonoidHom
  have hk : (φ.ker : Set _) = i.symm ⁻¹' (F.fixingSubgroup : Set _) :=
    Set.ext fun x => SetLike.ext_iff.mp F.restrictNormalHom_ker (i.symm x)
  have hc := x82 p ho hs he φ (by rw [hk]; exact F.fixingSubgroup_isOpen.preimage i.symm.continuous)
  rwa [MonoidHom.range_eq_top.mpr fun τ => let ⟨σ, h⟩ := AlgEquiv.restrictNormalHom_surjective Ki τ
    ⟨i σ, (congrArg _ (i.symm_apply_apply σ)).trans h⟩, card_top] at hc
private lemma x91a (p : ℕ) [hp : Fact p.Prime] {K Ω : Type*} [Field K] [CharZero K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] {ζ ζ1 ϖ : K}
    (hζ1 : IsPrimitiveRoot ζ1 p) (hζ0 : ζ ≠ 0) (hζv : ∀ r, q00 p K (ζ ^ r) = 0)
    (hζnp : ∀ y : K, y ^ p ≠ ζ) (hϖ0 : ϖ ≠ 0) (hϖ1 : q00 p K ϖ = 1) {ξ w : Ω}
    (hξ : ξ ^ p = algebraMap K Ω ζ) (hw : w ^ p = algebraMap K Ω ϖ) :
    let L : IntermediateField K Ω := adjoin K ({ξ, w} : Set Ω)
    FiniteDimensional K L ∧ Normal K L ∧ Module.finrank K L = p ^ 2 ∧
      ∀ τ : L ≃ₐ[K] L, τ ^ p = 1 := by
  let r2 : Fin 2 → Ω := ![ξ, w]; obtain ⟨h2f, h2n, Φ2, _⟩ := w1f hζ1 (⊥ : IntermediateField K Ω) ⊥
    (fun b ⟨y, hy⟩ => by
      obtain ⟨c, hc⟩ := mem_bot.mp y.2; have e : c ^ p = b := (algebraMap K Ω).injective
        (by rw [map_pow, hc]; exact congrArg (·.1) hy)
      exact (eq_one_iff _).mpr ⟨Units.mk0 c fun h => b.ne_zero
        (by rw [← e, h, zero_pow hp.out.ne_zero]), Units.ext e⟩)
    ![Units.mk0 ζ hζ0, Units.mk0 ϖ hϖ0] (fun e he => by
      obtain ⟨u, hu⟩ := (eq_one_iff _).mp he
      have hk : (u : K) ^ p = ζ ^ (e 0).val * ϖ ^ (e 1).val := by
        simpa [Fin.prod_univ_two] using congrArg Units.val hu
      have he1 : e 1 = 0 := by
        have hv := congrArg (q00 p K) hk
        rw [nV_pw p K u.ne_zero, nV_m p K (pow_ne_zero _ hζ0) (pow_ne_zero _ hϖ0),
          hζv, zero_add, nV_pw p K hϖ0, hϖ1, mul_one] at hv
        rw [← ZMod.natCast_zmod_val (e 1), ZMod.natCast_eq_zero_iff]
        exact Int.natCast_dvd_natCast.mp ⟨_, hv.symm⟩
      have he0 : e 0 = 0 := Classical.byContradiction fun hne => by
        rw [he1, ZMod.val_zero, pow_zero, mul_one] at hk; let a := (e 0)⁻¹.val
        have hm : (e 0).val * a % p = 1 := by
          have : Fact (1 < p) := ⟨hp.out.one_lt⟩
          have h1 : (((e 0).val * a : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
            rw [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            exact mul_inv_cancel₀ hne
          exact Eq.trans ((ZMod.natCast_eq_natCast_iff ((e 0).val * a) 1 p).mp h1)
            (Nat.mod_eq_of_lt hp.out.one_lt)
        exact hζnp ((u : K) ^ a * (ζ ^ ((e 0).val * a / p))⁻¹) (by
          rw [mul_pow, ← pow_mul, mul_comm a, pow_mul, hk, inv_pow, ← pow_mul, ← pow_mul,
            mul_comm _ p, show ζ ^ ((e 0).val * a) = ζ ^ (p * ((e 0).val * a / p)) * ζ by
              conv_lhs => rw [← Nat.div_add_mod ((e 0).val * a) p, hm, pow_add, pow_one],
            mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ hζ0), one_mul])
      ext i; fin_cases i <;> assumption) r2 (fun i => by fin_cases i <;> assumption)
  let L : IntermediateField K Ω := adjoin K ({ξ, w} : Set Ω)
  have hLe : L = (⊥ : IntermediateField K Ω) ⊔ adjoin K (Set.range r2) := by
    rw [bot_sup_eq]; exact congrArg (adjoin K) (Set.ext fun t =>
      ⟨fun h => h.elim (⟨0, ·.symm⟩) fun e => ⟨1, (Set.mem_singleton_iff.mp e).symm⟩,
       fun ⟨i, e⟩ => by fin_cases i <;> [exact .inl e.symm; exact .inr e.symm]⟩)
  have hLf : FiniteDimensional K L := hLe ▸ h2f; have hLn : Normal K L := hLe ▸ h2n
  let eL := (equivOfEq hLe).autCongr.trans Φ2; refine ⟨hLf, hLn, ?_, fun τ => eL.injective (by
    rw [map_pow, map_one]; exact Prod.ext (AlgEquiv.ext fun x => let ⟨c, hc⟩ := mem_bot.mp x.2
      (Subtype.ext hc : algebraMap K _ c = x) ▸ AlgEquiv.commutes _ c) (funext fun _ => by
        change Multiplicative.ofAdd (p • _) = Multiplicative.ofAdd 0
        rw [nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]))⟩
  have : IsGalois K L := .mk; have _ : IsGalois K (⊥ : IntermediateField K Ω) := .mk
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr eL.toEquiv, Nat.card_prod,
    IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot, one_mul, Nat.card_pi]
  simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
private lemma x91c (p : ℕ) [Fact p.Prime] (ho : Odd p) {s : ℕ} (hs : 1 ≤ s) {K Ω : Type*}
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] {Ki : IntermediateField K Ω} [IsGalois K Ki]
    {q : ℕ} [Fact (p ∣ q)] (hqe : q = p ^ s) (i : (Ki ≃ₐ[K] Ki) ≃ₜ* ZpSemidirect p q)
    (L0 L : IntermediateField K Ω) [FiniteDimensional K L0] [Normal K L0]
    [FiniteDimensional K L] [Normal K L] (h0 : L0 ≤ Ki) (hL : L ≤ Ki)
    (h0d : Module.finrank K L0 = p ^ 2) (hLd : Module.finrank K L = p ^ 2)
    (h0e : ∀ τ : L0 ≃ₐ[K] L0, τ ^ p = 1) (hLe : ∀ τ : L ≃ₐ[K] L, τ ^ p = 1) : L = L0 := by
  let J := L0 ⊔ L; have _ : FiniteDimensional K J := inferInstance
  have : Normal K J := @IntermediateField.normal_sup K Ω _ _ _ L0 L inferInstance inferInstance
  have : IsGalois K J := .mk; have := Module.Free.of_divisionRing K J
  have := Module.Free.of_divisionRing K L0; have := Module.Free.of_divisionRing K L
  have hJexp (τ : J ≃ₐ[K] J) : τ ^ p = 1 := by
    have hf (F : IntermediateField K Ω) [Normal K F] (h : F ≤ J)
        (he : ∀ g : F ≃ₐ[K] F, g ^ p = 1) : F ≤ (fixedField (zpowers (τ ^ p))).map J.val :=
      fun t ht => ⟨⟨t, h ht⟩, fun ⟨_, hg⟩ => by
        let _ : Algebra F J := (inclusion h).toRingHom.toAlgebra
        have : IsScalarTower K F J := .of_algebraMap_eq fun _ => rfl
        obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
        have c := (AlgEquiv.restrictNormal_commutes ((τ ^ p) ^ k) F ⟨t, ht⟩).symm
        rwa [show AlgEquiv.restrictNormal ((τ ^ p) ^ k) F = 1 by
          change AlgEquiv.restrictNormalHom F _ = 1; rw [map_zpow, map_pow, he, one_zpow]] at c,
        rfl⟩
    refine AlgEquiv.ext fun x => ?_
    obtain ⟨_, hy, e⟩ := sup_le (hf L0 le_sup_left h0e) (hf L le_sup_right hLe) x.2
    exact Subtype.ext e ▸ hy ⟨τ ^ p, mem_zpowers _⟩
  have hJKi : J ≤ Ki := sup_le h0 hL; let JK := (⊤ : IntermediateField K J).map (inclusion hJKi)
  let ej := IntermediateField.topEquiv.symm.trans ((⊤ : IntermediateField K J).equivMap
    (inclusion hJKi))
  have : FiniteDimensional K JK := Module.Finite.equiv ej.toLinearEquiv
  have : Normal K JK := .of_algEquiv ej; have hJle : Module.finrank K J ≤ p ^ 2 := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr ej.autCongr.toEquiv]
    exact x91b p ho hs hqe i JK fun τ => ej.symm.autCongr.injective (by rw[map_pow,map_one,hJexp])
  have hL0J : L0 = J := eq_of_le_of_finrank_eq le_sup_left (le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (f := (inclusion (le_sup_left : L0 ≤ J)).toLinearMap)
      (inclusion (le_sup_left : L0 ≤ J)).injective) (h0d ▸ hJle))
  exact eq_of_le_of_finrank_eq (le_sup_right.trans hL0J.symm.le) (hLd.trans h0d.symm)
private lemma x91d (p : ℕ) [hp : Fact p.Prime] (ho : Odd p) {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] {M : IntermediateField K Ω} [IsGalois K M]
    (ψG : (M ≃ₐ[K] M) →* HeisenbergFp p) (hψGc : Continuous ψG) (hψGs : Function.Surjective ψG) :
    let qZ := (mk' (heisenbergCenter p)).comp ψG; let L0 := (fixedField qZ.ker).map M.val
    FiniteDimensional K L0 ∧ Normal K L0 ∧ Module.finrank K L0 = p ^ 2 ∧
      (∀ τ : L0 ≃ₐ[K] L0, τ ^ p = 1) ∧ (fixedField qZ.ker).fixingSubgroup = qZ.ker := by
  let qZ := (mk' (heisenbergCenter p)).comp ψG
  have h0o : IsOpen (qZ.ker : Set (M ≃ₐ[K] M)) := (show (qZ.ker : Set (M ≃ₐ[K] M)) =
    ψG ⁻¹' (heisenbergCenter p : Set _) from Set.ext fun _ => eq_one_iff _) ▸
    (isOpen_discrete _).preimage hψGc
  obtain ⟨h0f, h0n, h0f', h0n', h0fx⟩ := q32 qZ.ker h0o
  have _ := h0f; have _ := h0n; have _ := h0f'; have _ := h0n'
  let L0M := fixedField qZ.ker; let L0 := L0M.map M.val; let e0 := L0M.equivMap M.val
  let aut0 := (InfiniteGalois.normalAutEquivQuotient ⟨qZ.ker, qZ.ker.isClosed_of_isOpen h0o⟩).symm
  have h0deg : Module.finrank K L0 = p ^ 2 := by
    have : IsGalois K L0M := .mk; have := Module.Free.of_divisionRing K L0M
    have := Module.Free.of_divisionRing K L0; have hm := card_mul_index (heisenbergCenter p)
    rw [← e0.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank, Nat.card_congr aut0.toEquiv,
      Nat.card_congr (quotientKerEquivOfSurjective qZ ((mk'_surjective _).comp hψGs)).toEquiv]
    have hc : Nat.card (heisenbergCenter p) = p := (Nat.card_congr
      ⟨fun x => x.1.2.2, fun c => ⟨(0, 0, c), rfl, rfl⟩,
        fun ⟨_, a, b⟩ => Subtype.ext (Prod.ext a.symm (Prod.ext b.symm rfl)), fun _ => rfl⟩).trans
      (Nat.card_zmod p)
    rw [pr_06, hc, index, pow_succ' p 2] at hm; exact Nat.eq_of_mul_eq_mul_left hp.out.pos hm
  have h0exp (τ : L0 ≃ₐ[K] L0) : τ ^ p = 1 := (e0.symm.autCongr.trans aut0).injective (by
    obtain ⟨σ, hσ⟩ := mk_surjective ((e0.symm.autCongr.trans aut0) τ)
    rw [map_pow, map_one, ← hσ, ← mk_pow, eq_one_iff]; exact (eq_one_iff _).mpr
      (by rw [map_pow, hFp_p p ho]; exact one_mem _))
  exact ⟨h0f', h0n', h0deg, h0exp, h0fx⟩
private lemma x91 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) {s : ℕ} (hs : 1 ≤ s) (K : Type*)
    [Field K] [CharZero K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {q : ℕ} [Fact (p ∣ q)]
    (hqe : q = p ^ s) {ζ ζ0 : K} (hζ : IsPrimitiveRoot ζ q) (hζ0p : IsPrimitiveRoot ζ0 (p ^ s))
    (hζ0np : ∀ y : K, y ^ p ≠ ζ0) {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {ξ : Ω}
    (hξ : ξ ^ p = algebraMap K Ω ζ) {ϖ:K} (hϖ : IsUniformizer p K ϖ) {M Ki : IntermediateField K Ω}
    [Normal K M] [Normal K Ki] (hkle : Ki ≤ M) (hξK : ξ ∈ Ki) (hwK : ∀ w : Ω,
      w ^ p = algebraMap K Ω ϖ → w ∈ Ki) (isoK : (Ki ≃ₐ[K] Ki) ≃ₜ* ZpSemidirect p q)
    (ψG : (M ≃ₐ[K] M) →* HeisenbergFp p) (hψGc : Continuous ψG) (hψGs : Function.Surjective ψG)
    (hψGk : ∀ σ : M ≃ₐ[K] M, (∀ α : M, α.1 ∈ Ki → σ α = α) → ψG σ ∈ heisenbergCenter p) :
    ∃ y : IntermediateField.adjoin K ({ξ} : Set Ω), y ≠ 0 ∧ Algebra.norm K y = ϖ := by
  let G := (M ≃ₐ[K] M); have : IsGalois K M := .mk; have _ : IsGalois K Ki := .mk
  have hζs : IsPrimitiveRoot ζ (p ^ s) := hqe ▸ hζ
  have hζ1 : IsPrimitiveRoot (ζ ^ p ^ (s - 1)) p := w0b hp.out hs hζs
  let U := ψG.ker; have hUo : IsOpen (U : Set G) := (isOpen_discrete ({1} : Set _)).preimage hψGc
  obtain ⟨_, hEn, hEf', hEn', _⟩ := q32 U hUo; have _ := hEn
  let EM := fixedField U; let E := EM.map M.val; let eE := EM.equivMap M.val
  let qZ := (mk' (heisenbergCenter p)).comp ψG; let L0 := (fixedField qZ.ker).map M.val
  obtain ⟨h0f', h0n', h0deg, h0exp, h0fx⟩ := x91d p hodd ψG hψGc hψGs
  have _ := h0f'; have _ := h0n'; have hL0Ki : L0 ≤ Ki := by
    let inc : Ki →ₐ[K] M := inclusion hkle; let _ : Algebra Ki M := inc.toRingHom.toAlgebra
    have : IsScalarTower K Ki M := .of_algebraMap_eq fun _ => rfl; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, _, rfl⟩ : x ∈ (⊤ : IntermediateField K Ki).map inc :=
      InfiniteGalois.fixedField_fixingSubgroup ((⊤ : IntermediateField K Ki).map inc) ▸
        fun ⟨σ, hσ⟩ => hx ⟨σ, (eq_one_iff _).mpr
          (hψGk σ fun α hα => hσ ⟨_, ⟨α.1, hα⟩, trivial, rfl⟩)⟩
    exact y.2
  have hUW : U ≤ qZ.ker := fun _ h => (eq_one_iff _).mpr ((show ψG _ = 1 from h) ▸ one_mem _)
  obtain ⟨w, hw⟩ := exists_pow_nat_eq (algebraMap K Ω ϖ) hp.out.pos
  obtain ⟨hϖ0, hϖ1⟩ := (q14 p K ϖ).mp hϖ; have hζ0 := hζs.ne_zero (pow_ne_zero s hp.out.ne_zero)
  have hζv r : q00 p K (ζ ^ r) = 0 :=
    (mul_eq_zero.mp ((nV_pw p K (pow_ne_zero r hζ0) (p ^ s)).symm.trans
      (by rw [← pow_mul, mul_comm, pow_mul, hζs.pow_eq_one, one_pow, nV_1]))).resolve_left
      (by exact_mod_cast pow_ne_zero s hp.out.ne_zero)
  have hζnp (y : K) (hy : y ^ p = ζ) : False :=
    let ⟨k, _, hk⟩ := hζs.eq_pow_of_pow_eq_one hζ0p.pow_eq_one
    hζ0np (y ^ k) (by rw [← pow_mul, mul_comm, pow_mul, hy, hk])
  have hζϖ (r) (y : K) (hy : y ^ p = ζ ^ r * ϖ) : False := by
    have hy0 : y ≠ 0 := fun h => mul_ne_zero (pow_ne_zero r hζ0) hϖ0
      (by rw [← hy, h, zero_pow hp.out.ne_zero])
    have hv := congrArg (q00 p K) hy
    rw [nV_pw p K hy0, nV_m p K (pow_ne_zero r hζ0) hϖ0, hζv, zero_add, hϖ1] at hv
    exact (Int.le_of_dvd one_pos ⟨_, hv.symm⟩).not_gt (by exact_mod_cast hp.out.one_lt)
  let L : IntermediateField K Ω := adjoin K ({ξ, w} : Set Ω)
  obtain ⟨hLf, hLn, hLdeg, hLexp⟩ := x91a p hζ1 hζ0 hζv hζnp hϖ0 hϖ1 hξ hw
  have _ := hLf; have _ := hLn; have hLKi : L ≤ Ki := adjoin_le_iff.mpr fun _ h =>
    h.elim (· ▸ hξK) fun e => (Set.mem_singleton_iff.mp e).symm ▸ hwK _ hw
  have hLL0 : L = L0 := x91c p hodd hs hqe isoK L0 L hL0Ki hLKi h0deg hLdeg h0exp hLexp
  let nE := InfiniteGalois.normalAutEquivQuotient ⟨U, U.isClosed_of_isOpen hUo⟩
  obtain ⟨gIso, hgIso⟩ : ∃ gIso : (E ≃ₐ[K] E) ≃* HeisenbergFp p,
      ∀ σ g0, AlgEquiv.restrictNormal g0 EM = eE.symm.autCongr σ → gIso σ = ψG g0 :=
    ⟨(eE.symm.autCongr.trans nE.symm).trans (quotientKerEquivOfSurjective ψG hψGs), fun σ g0 h =>
      congrArg (quotientKerEquivOfSurjective ψG hψGs) (show nE.symm (eE.symm.autCongr σ) =
        QuotientGroup.mk g0 from nE.injective ((nE.apply_symm_apply _).trans h.symm))⟩
  have hLE : L ≤ E := hLL0.symm ▸ fun _ ⟨x, hx, e⟩ => ⟨x, fun ⟨σ, h⟩ => hx ⟨σ, hUW h⟩, e⟩
  have _ := hEf'; have _ := hEn'; refine x96 hodd hζ1 hζnp hζϖ hξ hw E hLE gIso fun σ => ?_
  change (∀ x : E, (x : Ω) ∈ L → σ x = x) ↔ _; rw [hLL0]
  obtain ⟨g0, hg0⟩ := AlgEquiv.restrictNormalHom_surjective M (eE.symm.autCongr σ)
  have ha (x : EM) : (σ (eE x) : Ω) = (g0 x.1 : Ω) :=
    (congrArg (·.1) (eE.apply_symm_apply (σ (eE x)))).symm.trans
      ((congrArg (fun f : EM ≃ₐ[K] EM => ((f x : M) : Ω)) hg0.symm).trans
        (congrArg (fun a : M => (a : Ω)) (AlgEquiv.restrictNormal_commutes g0 EM x)))
  rw [hgIso σ g0 hg0]; exact ⟨fun hf => (eq_one_iff _).mp (show g0 ∈ qZ.ker by
    rw [← h0fx]; intro y; have hE : y.1 ∈ EM := fun ⟨u, hu⟩ => y.2 ⟨u, hUW hu⟩
    exact Subtype.ext ((ha ⟨y.1, hE⟩).symm.trans (congrArg (·.1) (hf (eE ⟨y.1, hE⟩)
      ⟨y.1, y.2, rfl⟩)))), fun hc x ⟨y, hy, hey⟩ => by
    have hE : y ∈ EM := fun ⟨u, hu⟩ => hy ⟨u, hUW hu⟩
    rw [show x = eE ⟨y, hE⟩ from Subtype.ext hey.symm]
    exact Subtype.ext ((ha ⟨y, hE⟩).trans (congrArg (·.1) (hy ⟨g0, (eq_one_iff _).mpr hc⟩)))⟩
/-- Arithmetic uniformizer characterization of equivariant Demushkin bases of `Gal(K(p)/K)`. -/
theorem arithmetic_demushkin_uniformizer_iff (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (heven : Even (Module.finrank ℚ_[p] K))
    (hq : 1 < pPowerRootsCard p K) [hqf : Fact (p ∣ pPowerRootsCard p K)]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (pPowerRootsCard p K))
    {ξ : AlgebraicClosure K} (hξ : ξ ^ p = algebraMap K (AlgebraicClosure K) ζ)
    (ιG : DemushkinGroup p (pPowerRootsCard p K) (Module.finrank ℚ_[p] K / 2 + 1) ≃ₜ*
      (maxProPExt p K ≃ₐ[K] maxProPExt p K))
    (hιG : ∀ (a : DemushkinGroup p (pPowerRootsCard p K) (Module.finrank ℚ_[p] K / 2 + 1))
        (m : ℕ) (η : maxProPExt p K), η ^ (p ^ m) = 1 →
          ∃ u : ℕ, (p : ℤ_[p]) ^ m ∣
              ((dualizingChar p (pPowerRootsCard p K)
                (Module.finrank ℚ_[p] K / 2 + 1) a).1 - (u : ℤ_[p])) ∧
            ιG a η = η ^ u)
    {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    let d := Module.finrank ℚ_[p] K
    let G := (maxProPExt p K ≃ₐ[K] maxProPExt p K)
    IsClosedNormalGenByLe G (kummerKer p K ϖ) (d + 1) ∧
    ¬ IsClosedNormalGenByLe G (kummerKer p K ϖ) (d - 1) ∧
    (HasEquivariantDemushkinBasis p K ϖ ↔ IsClosedNormalGenByLe G (kummerKer p K ϖ) d) ∧
    (HasEquivariantDemushkinBasis p K ϖ ↔
      ¬ ∃ y : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
          y ≠ 0 ∧ Algebra.norm K y = ϖ) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let Ω := AlgebraicClosure K; let d := Module.finrank ℚ_[p] K
  let q := pPowerRootsCard p K; let g := d / 2 + 1
  let M := maxProPExt p K; let Ki := kummerExt p K ϖ; let G := (M ≃ₐ[K] M)
  obtain ⟨s, ζ0, hs, hqe, hζ0p, hζ0np, hpm1⟩ := x50 p K hq
  have h2g : 2 * g = d + 2 := by obtain ⟨_, _⟩ := heven; omega
  have hg2 : 2 ≤ g := by
    obtain ⟨_, rfl⟩ := hodd; have := hp.out.two_le; have := Nat.le_of_dvd Module.finrank_pos hpm1
    omega
  obtain ⟨_, _, _, _, _, _, hkle, hkn, isoK, _, _⟩ := x4d p hodd K hq hϖ
  have : Normal K M := q25 p K; have _ : Normal K Ki := hkn
  have : IsGalois K M := .mk; have _ : IsGalois K Ki := .mk
  obtain ⟨_, ιH, hιH⟩ := kummer_galois_iso_demushkin2 p hodd K hq hϖ
  let inc : Ki →ₐ[K] M := inclusion hkle
  obtain ⟨resK, hrK, hrKs⟩ : ∃ r : G →* (Ki ≃ₐ[K] Ki),
      (∀ σ x, (r σ x : Ω) = (σ (inc x) : Ω)) ∧ Function.Surjective r := by
    let _ : Algebra Ki M := inc.toRingHom.toAlgebra
    have : IsScalarTower K Ki M := .of_algebraMap_eq fun _ => rfl
    exact ⟨AlgEquiv.restrictNormalHom Ki,
      fun σ x => congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ Ki x),
      AlgEquiv.restrictNormalHom_surjective M⟩
  have hrKk : (resK.ker : Set G) = kummerKer p K ϖ := Set.ext fun σ =>
    ⟨fun h α hα => Subtype.ext (by have := (hrK σ ⟨α.1, hα⟩).symm; rwa [h] at this),
     fun h => AlgEquiv.ext fun x => Subtype.ext ((hrK σ x).trans (congrArg (·.1) (h _ x.2)))⟩
  have hrKc : Continuous resK := continuous_of_continuousAt_one resK (continuousAt_def.mpr
    fun U hU => by
      obtain ⟨V, hVU, hVo, h1⟩ := mem_nhds_iff.mp (by rwa [map_one] at hU)
      obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K Ki V).mp (hVo.mem_nhds h1)
      have _ := hF; have _ : FiniteDimensional K (F.map inc) :=
        Module.Finite.equiv (F.equivMap inc).toLinearEquiv
      exact Filter.mem_of_superset ((F.map inc).fixingSubgroup_isOpen.mem_nhds (one_mem _))
        fun σ hσ => hVU (hFs fun x => Subtype.ext
          ((hrK σ x).trans (congrArg (·.1) (hσ ⟨_, x, x.2, rfl⟩)))))
  let π := ιH.toMulEquiv.toMonoidHom.comp (resK.comp ιG.toMulEquiv.toMonoidHom)
  have hπc : Continuous π := ιH.continuous.comp (hrKc.comp ιG.continuous)
  have hπs : Function.Surjective π :=
    ιH.surjective.comp (hrKs.comp ιG.surjective)
  have hπk : (π.ker : Set _) = ιG.symm '' kummerKer p K ϖ := Set.ext fun a => by
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← hrKk]; change ιH.toMulEquiv (resK (ιG a)) = 1 ↔ _
    rw [MulEquiv.map_eq_one_iff]
    exact ⟨fun h => ⟨_, h, ιG.symm_apply_apply a⟩, by rintro ⟨_, h, rfl⟩; rwa [ιG.apply_symm_apply]⟩
  have hkiff r : IsClosedNormalGenByLe _ (π.ker : Set _) r ↔
      IsClosedNormalGenByLe G (kummerKer p K ϖ) r :=
    ⟨fun ⟨y, h⟩ => ⟨ιG ∘ y, by
      rw [pr_10 ιG, h, hπk, ← Set.image_comp]
      change (ιG ∘ ιG.symm) '' _ = _; simp only [Function.comp_def, ιG.apply_symm_apply,
        Set.image_id']⟩,
     fun ⟨y, h⟩ => ⟨ιG.symm ∘ y, by rw [pr_10 ιG.symm, h, hπk]⟩⟩
  have hζs : IsPrimitiveRoot ζ (p ^ s) := hqe ▸ hζ
  have hζ1 : IsPrimitiveRoot (ζ ^ p ^ (s - 1)) p := w0b hp.out hs hζs
  have hχ : dualizingChar p q g = (dualizingChar p q 1).comp π := MonoidHom.ext fun a =>
    Subtype.ext (eq_of_sub_eq_zero (s7_eq0 fun m => by
      obtain ⟨η, hη⟩ : ∃ η : Ki, IsPrimitiveRoot η (p ^ m) := by
        induction m with
        | zero => exact ⟨1, .one⟩
        | succ n ih =>
          rcases n with _ | n
          · exact ⟨algebraMap K Ki _, pow_one p ▸ hζ1.map_of_injective (algebraMap K Ki).injective⟩
          · obtain ⟨η, hη⟩ := ih; obtain ⟨ω, hp0⟩ := exists_pow_nat_eq (η : Ω) hp.out.pos
            have h1 : ω ^ p ^ (n + 2) = 1 := by
              rw [pow_succ', pow_mul, hp0]; exact congrArg (·.1) hη.pow_eq_one
            exact ⟨⟨ω, subset_adjoin K _ ⟨n + 2, .inl h1⟩⟩, x26 hp.out
              (Subtype.ext h1) fun e => (Nat.pow_lt_pow_right hp.out.one_lt n.lt_succ_self).not_ge
                (Nat.le_of_dvd (pow_pos hp.out.pos _) (hη.dvd_of_pow_eq_one _ (Subtype.ext
                  (by simpa [← hp0, ← pow_mul, ← pow_succ'] using congrArg (·.1) e))))⟩
      obtain ⟨u1, d1, a1⟩ := hιG a m (inc η) (by rw [← map_pow, hη.pow_eq_one, map_one])
      obtain ⟨u2, d2, a2⟩ := hιH (resK (ιG a)) m η hη.pow_eq_one
      have f u : η ^ (u % p ^ m) = η ^ u := by
        conv_rhs => rw [← Nat.div_add_mod u (p ^ m), pow_add, pow_mul, hη.pow_eq_one, one_pow]
        exact (one_mul _).symm
      have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
      have hd : (p : ℤ_[p]) ^ m ∣ ((u1 : ℤ_[p]) - u2) := (pr_05 m _).mp (by
        simp only [map_sub, map_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
        exact x05 hη (Nat.mod_lt _ (pow_pos hp.out.pos m))
          (Nat.mod_lt _ (pow_pos hp.out.pos m)) ((f u1).trans ((Subtype.ext
            ((show ((ιG a) (inc η) : Ω) = (η : Ω) ^ u1 from congrArg (·.1) a1).symm.trans
              ((hrK (ιG a) η).symm.trans (congrArg (·.1) a2)))).trans (f u2).symm)))
      convert dvd_add (dvd_sub d1 d2) hd using 1
      change (dualizingChar p q g a).1 - (dualizingChar p q 1 (π a)).1 =
        ((dualizingChar p q g a).1 - u1) - ((dualizingChar p q 1 (π a)).1 - u2) + _; ring))
  obtain ⟨hd1, hnd1, hdi⟩ := normal_gen_demushkin_kernel_dichotomy p q hodd hg2 π hπc hπs
  have hkd : IsClosedNormalGenByLe G (kummerKer p K ϖ) d ↔ ¬ HasHeisenbergLift p π := by
    rw [← hkiff, ← show 2 * g - 2 = d by omega]; exact hdi
  have heq : HasEquivariantDemushkinBasis p K ϖ ↔ ¬ HasHeisenbergLift p π :=
    ⟨fun ⟨x, _, _, hk⟩ => hkd.mp ⟨fun i => x i.succ.succ, hk⟩, fun hno => by
      have hst : ∀ (q0 : ℕ) [Fact (p ∣ q0)], q0 = p ^ s →
          ∀ π0 : DemushkinGroup p q0 g →* DemushkinGroup p q0 1, Continuous π0 →
            Function.Surjective π0 → ¬ HasHeisenbergLift p π0 →
            dualizingChar p q0 g = (dualizingChar p q0 1).comp π0 →
            ∃ x : Fin (2 * g) → DemushkinGroup p q0 g,
              (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
              demushkinRelator q0 (2 * g - 2) (fun i => x (i.cast (by omega))) = 1 ∧
              π0 (x ⟨0, by omega⟩) = demushkinGen p q0 1 0 ∧
              π0 (x ⟨1, by omega⟩) = demushkinGen p q0 1 1 ∧
              ∀ j : Fin (2 * g), 2 ≤ j.1 → π0 (x j) = 1 := by
        rintro _ _ rfl; exact s6_stdB p hodd hs hg2
      obtain ⟨x, hxt, hxr, hx0, hx1, hxk⟩ := hst q hqe π hπc hπs hno hχ
      let y : Fin (2 * g - 2) → _ := fun i => x ⟨i.1 + 2, by omega⟩
      have hN := s7_tKer hg2 π hπc x hxt hxr hx0 hx1 hxk
      let xG : Fin (d + 2) → G := fun i => ιG (x (i.cast h2g.symm))
      refine ⟨xG, top_unique fun σ _ => ?_, ?_, ?_⟩
      · have hcl : Set.range xG = ιG.toMonoidHom '' Set.range x := Set.ext fun _ =>
          ⟨by rintro ⟨i, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩,
           by rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j.cast h2g, rfl⟩⟩
        change σ ∈ _root_.closure (Subgroup.closure (Set.range xG) : Set G)
        rw [hcl, ← MonoidHom.map_closure, Subgroup.coe_map]
        exact (ιG.toHomeomorph.image_closure (Subgroup.closure (Set.range x) : Set _)).subset
          ⟨ιG.symm σ, show _ ∈ (Subgroup.closure _).topologicalClosure from hxt.symm ▸ trivial,
            ιG.apply_symm_apply σ⟩
      · have hr := (congrArg ιG.toMonoidHom hxr).trans (map_one ιG.toMonoidHom)
        unfold demushkinRelator at hr ⊢; rw [map_mul, map_pow, w15 ιG.toMonoidHom _] at hr
        exact (congrArg (_ * ·) ((show commPairProd (d / 2 + 1) _ = commPairProd (d / 2 + 1)
          (ιG.toMonoidHom ∘ fun i => if h : i < 2 * g - 2 + 2 then x ((⟨i, h⟩ : Fin _).cast
            (by omega)) else 1) from congrArg _ (funext fun i => by
              dsimp; by_cases hi : i < d + 2
              · rw [dif_pos hi, dif_pos (by omega)]; rfl
              · rw [dif_neg hi, dif_neg (by omega), map_one])).trans
          (congrArg₂ commPairProd (by omega) rfl))).trans hr
      · have hrng : Set.range (fun i : Fin d => xG i.succ.succ) = Set.range (ιG ∘ y) :=
          Set.ext fun _ => ⟨by rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩,
            by rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩⟩
        change _root_.closure ((Subgroup.normalClosure _ : Subgroup G) : Set G) = _
        rw [hrng, pr_10 ιG, show _root_.closure ((Subgroup.normalClosure
          (Set.range y) : Subgroup _) : Set _) = (π.ker : Set (DemushkinGroup p q g)) from hN, hπk,
          ← Set.image_comp]
        change (ιG ∘ ιG.symm) '' _ = _
        simp only [Function.comp_def, ιG.apply_symm_apply, Set.image_id']⟩
  have hnorm : HasHeisenbergLift p π ↔
      ∃ y : adjoin K ({ξ} : Set Ω), y ≠ 0 ∧ Algebra.norm K y = ϖ :=
    ⟨fun ⟨ψ, hψc, hψs, hψk⟩ => x91 p hodd hs K hqe hζ hζ0p hζ0np hξ hϖ hkle
      (subset_adjoin K _ ⟨s + 1, .inl (by
        rw [pow_succ', pow_mul, hξ, ← map_pow, ← hqe, hζ.pow_eq_one, map_one])⟩)
      (fun _ hw => subset_adjoin K _ ⟨1, .inr (by rwa [pow_one])⟩) isoK
      (ψ.comp ιG.symm.toMulEquiv.toMonoidHom) (hψc.comp ιG.symm.continuous)
      (hψs.comp ιG.symm.surjective) (fun σ hσ => hψk _ (by
        rw [← SetLike.mem_coe, hπk]; exact ⟨σ, hσ, rfl⟩)),
     fun hn => Classical.not_not.mp fun hno =>
       (norm_uniformizer_heisenberg_obstruction p hodd K hq hζ hξ hϖ hn).1 (hkd.mpr hno)⟩
  exact ⟨(hkiff _).mp (by rwa [show 2 * g - 2 + 1 = d + 1 by omega] at hd1),
    fun h => hnd1 (by rw [show 2 * g - 2 - 1 = d - 1 by omega]; exact (hkiff _).mpr h),
    heq.trans hkd.symm, heq.trans (not_congr hnorm)⟩

/-- Cyclotomic `p`-adic uniformizer classification (`K = ℚ_[p](ζ_{p^s})`, `Odd p`, `s ≥ 1`). -/
theorem cyclotomic_demushkin_uniformizer_iff (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤)
    [hqf : Fact (p ∣ pPowerRootsCard p K)]
    (ιG : DemushkinGroup p (pPowerRootsCard p K) (Module.finrank ℚ_[p] K / 2 + 1) ≃ₜ*
      (maxProPExt p K ≃ₐ[K] maxProPExt p K))
    (hιG : ∀ (a : DemushkinGroup p (pPowerRootsCard p K) (Module.finrank ℚ_[p] K / 2 + 1))
        (m : ℕ) (η : maxProPExt p K), η ^ (p ^ m) = 1 →
          ∃ u : ℕ, (p : ℤ_[p]) ^ m ∣
              ((dualizingChar p (pPowerRootsCard p K)
                (Module.finrank ℚ_[p] K / 2 + 1) a).1 - (u : ℤ_[p])) ∧
            ιG a η = η ^ u) :
    (∀ ϖ : K, IsUniformizer p K ϖ →
      (HasEquivariantDemushkinBasis p K ϖ ↔
        IsClosedNormalGenByLe (maxProPExt p K ≃ₐ[K] maxProPExt p K)
          (kummerKer p K ϖ) (Module.finrank ℚ_[p] K)) ∧
      (HasEquivariantDemushkinBasis p K ϖ ↔
        ¬ ∃ z : ℤ_[p],
            Algebra.norm ℚ_[p] ϖ = (p : ℚ_[p]) * (1 + (p : ℚ_[p]) ^ (s + 1) * (z : ℚ_[p])))) ∧
    (∀ c : Fin p, let ϖc : K := (1 + (c.1 : K) * (p : K)) * (1 - ζ)
      IsUniformizer p K ϖc ∧ (HasEquivariantDemushkinBasis p K ϖc ↔ c ≠ 0)) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨hdeg, _, _, _, _, _, hqe⟩ := w04 p hodd hs K hζ hgen
  have hev : Even (Module.finrank ℚ_[p] K) := let ⟨t, ht⟩ := hodd
    ⟨p ^ (s - 1) * t, by rw [hdeg, show p - 1 = 2 * t by have := hp.out.two_le; omega]; ring⟩
  have hq : 1 < pPowerRootsCard p K := hqe ▸ one_lt_pow₀ hp.out.one_lt (by omega)
  obtain ⟨ξ, hξ⟩ := exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) ζ) hp.out.pos
  obtain ⟨hd, hf⟩ := cyclotomic_uniformizer_norm_dichotomy p hodd hs K hζ hgen hξ
  have ap {ϖ} (h : IsUniformizer p K ϖ) :=
    arithmetic_demushkin_uniformizer_iff p hodd K hev hq (hqe ▸ hζ) hξ ιG hιG h
  exact ⟨fun ϖ hϖ => ⟨(ap hϖ).2.2.1, (ap hϖ).2.2.2.trans (not_congr (hd ϖ hϖ))⟩,
    fun c => ⟨(hf c).1, (ap (hf c).1).2.2.2.trans (not_congr (hf c).2)⟩⟩

end ProPDemushkinFinal

end Mathoverflow512667

end
