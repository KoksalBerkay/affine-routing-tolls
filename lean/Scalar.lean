import Init

/-! Integer scalar lemmas for the affine toll certificate.
Every rational application uses a positive common denominator. -/
namespace AffineRoutingTolls

/-- The completed-square identity, before checking signs. -/
theorem completedSquare (a b c u : Int) :
    (2 * a * u + b) * (2 * a * u + b) + (4 * a * c - b * b) =
      4 * a * (a * u * u + b * u + c) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_eq_add_neg, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm]
  have hf (x : Int) : x * 4 = x * 2 + x * 2 := by
    change x * (2 + 2) = x * 2 + x * 2
    exact Int.mul_add _ _ _
  simp only [show (2 : Int) * 2 = 4 from by decide, hf u, Int.mul_add]
  omega

private theorem nonneg_of_pmul (a x : Int) (ha : 0 < a) (h : 0 ≤ a * x) : 0 ≤ x := by
  by_cases hx : 0 ≤ x
  · exact hx
  · have hn : x < 0 := by omega
    have ht := Int.mul_neg_of_pos_of_neg ha hn
    omega

/-- Strictly positive quadratic coefficient and a nonnegative completed-square
remainder imply that the quadratic is nonnegative everywhere. -/
theorem quadraticNonnegative (a b c u : Int)
    (ha : 0 < a) (hrem : 0 ≤ 4 * a * c - b * b) : 0 ≤ a * u * u + b * u + c := by
  have hs : 0 ≤ (2 * a * u + b) * (2 * a * u + b) := by
    have key (x : Int) : 0 ≤ x * x := by
      by_cases hx : 0 ≤ x
      · exact Int.mul_nonneg hx hx
      · have hy : 0 ≤ -x := by omega
        simpa [Int.neg_mul, Int.mul_neg] using Int.mul_nonneg hy hy
    exact key _
  have he := completedSquare a b c u
  have hz : 0 ≤ 4 * a * (a * u * u + b * u + c) := by omega
  exact nonneg_of_pmul (4 * a) _ (Int.mul_pos (by decide : (0 : Int) < 4) ha) hz

/-- Multiplication by the length clears the affine interpolation denominator. -/
theorem affineInterpolation (a b w u : Int) :
    w * (a + b * u) = (w - u) * a + u * (a + b * w) := by
  simp only [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

/-- On a closed interval, nonnegative affine endpoint values suffice. -/
theorem affineNonnegative (a b w u : Int) (hw : 0 < w)
    (hu : 0 ≤ u) (huw : u ≤ w) (h0 : 0 ≤ a) (h1 : 0 ≤ a + b * w) :
    0 ≤ a + b * u := by
  have hleft := Int.mul_nonneg (show 0 ≤ w - u by omega) h0
  have hright := Int.mul_nonneg hu h1
  have hid := affineInterpolation a b w u
  exact nonneg_of_pmul w _ hw (by omega)

#print axioms completedSquare
#print axioms quadraticNonnegative
#print axioms affineInterpolation
#print axioms affineNonnegative


/-- Integer coefficients for a rational argument x/d after clearing d². -/
theorem rationalQuadraticNonnegative (a b c x d : Int)
    (ha : 0 < a) (hrem : 0 ≤ 4 * a * c - b * b) :
    0 ≤ a * x * x + (b * d) * x + c * d * d := by
  have hid : 4 * a * (c * d * d) - (b * d) * (b * d) =
      (4 * a * c - b * b) * (d * d) := by
    simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hs (v : Int) : 0 ≤ v * v := by
    by_cases hv : 0 ≤ v
    · exact Int.mul_nonneg hv hv
    · have hneg : 0 ≤ -v := by omega
      simpa [Int.neg_mul, Int.mul_neg] using Int.mul_nonneg hneg hneg
  exact quadraticNonnegative a (b * d) (c * d * d) x ha
    (hid ▸ Int.mul_nonneg hrem (hs d))

#print axioms rationalQuadraticNonnegative

/-! Fractions are not normalized. Every comparison checks that both denominators
are positive, then uses signed integer arithmetic. No numerical approximation. -/
structure F where
  num : Int
  den : Int

def frac (n d : Int) : F := ⟨n,d⟩

instance (n : Nat) : OfNat F n := ⟨frac (Int.ofNat n) 1⟩
instance : Add F := ⟨fun x y => frac (x.num * y.den + y.num * x.den) (x.den * y.den)⟩
instance : Sub F := ⟨fun x y => frac (x.num * y.den - y.num * x.den) (x.den * y.den)⟩
instance : Mul F := ⟨fun x y => frac (x.num * y.num) (x.den * y.den)⟩
instance : Div F := ⟨fun x y => frac (x.num * y.den) (x.den * y.num)⟩

abbrev elt (x y : F) : Prop := 0 < x.den ∧ 0 < y.den ∧ x.num * y.den < y.num * x.den
abbrev ele (x y : F) : Prop := 0 < x.den ∧ 0 < y.den ∧ x.num * y.den ≤ y.num * x.den
abbrev equiv (x y : F) : Prop := 0 < x.den ∧ 0 < y.den ∧ x.num * y.den = y.num * x.den

structure Params where
  e : F
  e0 : F
  alpha : F
  beta : F
  theta : F
  l : F
  gamma : F

def permanent : Params := ⟨frac 23 500, frac 459 10000, frac 447 500,
  frac 1187 1000, frac 8 9, 4, frac 100 127⟩
def temporary : Params := ⟨frac 91 2000, frac 181 4000, frac 179 200,
  frac 5 4, frac 8 9, 2, frac 159 200⟩

def w (p : Params) : F := 4 * p.e
def z (p : Params) : F := 1 - p.theta
def tau (p : Params) : F := p.beta - p.alpha
def eta (p : Params) : F := p.gamma - frac 3 4
def U (p : Params) (u : F) : F := 1 + u / z p
def carry (p : Params) : F :=
  tau p * (w p + z p) * (w p + z p) / (4 * z p * (p.l - 1))
def active (p : Params) (d u : F) : F :=
  (1 - p.gamma * p.alpha) * (p.alpha * (1 - u / p.theta) - d) + (u - 1) / 4

abbrev basic (p : Params) : Prop :=
  elt 0 (eta p) ∧ elt (eta p) p.e0 ∧ elt p.e0 p.e ∧
  elt 0 p.theta ∧ elt (w p) p.theta ∧ elt p.theta p.alpha ∧
  elt p.alpha (1 + w p) ∧ elt (1 + w p) p.beta ∧
  elt p.beta (p.alpha * p.l) ∧ elt (1 + w p) (p.theta * p.l) ∧
  elt (w p * U p (w p)) 1 ∧ elt 0 (1 - p.gamma * p.beta)

/-- Coefficients of the middle quadratic V u²+B u+C. -/
def midK (p : Params) (s h : F) : F := (s - 1) * (p.theta / s - 4 * h)
def midC (p : Params) (s t0 : F) : F := p.theta * (1 - 1 / s) + t0
def midP (p : Params) (s t0 h d : F) : F := 4 * h + d + midC p s t0
def midV (p : Params) (s t0 : F) : F := midC p s t0 / z p
def midB (p : Params) (s t0 h d : F) : F := midP p s t0 h d - w p * midV p s t0
def midA0 (p : Params) (s t0 h d : F) : F := midK p s h - w p * midP p s t0 h d
def midMinimum (p : Params) (s t0 h d : F) : F :=
  midA0 p s t0 h d - (midB p s t0 h d * midB p s t0 h d) / (4 * midV p s t0)

abbrev midpoint (p : Params) (s t0 h d : F) : Prop :=
  ele (4 * h) (p.theta / s) ∧ elt 0 (midV p s t0) ∧ elt 0 (midMinimum p s t0 h d)

def far (p : Params) (d : F) : F := p.e0 - (frac 1 4 + 4 * p.e0) * d - eta p
def cap (p : Params) (d : F) : F :=
  1 + (p.beta - 1) / w p - 2 * (d + tau p * U p (w p))

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 2000

/-- Permanent, nondecreasing own-flow toll construction: exact scalar table. -/
theorem permanentCertificate :
    basic permanent ∧
    equiv (1 / permanent.gamma) (frac 127 100) ∧
    equiv (carry permanent) (frac 2018477 105468750) ∧
    elt 0 (active permanent (carry permanent) 0) ∧
    elt 0 (active permanent (carry permanent) (w permanent)) ∧
    midpoint permanent permanent.beta (tau permanent) (eta permanent) (carry permanent) ∧
    midpoint permanent permanent.l (tau permanent) (eta permanent) (carry permanent) ∧
    elt 0 (far permanent (carry permanent)) ∧
    elt 0 (cap permanent (carry permanent)) := by
  unfold basic midpoint equiv elt ele
  repeat first | decide | apply And.intro

/-- Temporary plateau construction: exact scalar table, not a monotone toll claim. -/
theorem temporaryCertificate :
    basic temporary ∧
    equiv (1 / temporary.gamma) (frac 200 159) ∧
    elt 0 (active temporary 0 0) ∧
    elt 0 (active temporary 0 (w temporary)) ∧
    midpoint temporary temporary.beta (tau temporary) (eta temporary) 0 ∧
    midpoint temporary temporary.beta 0 temporary.e0 0 ∧
    midpoint temporary temporary.l 0 temporary.e0 0 := by
  unfold basic midpoint equiv elt ele
  repeat first | decide | apply And.intro

#print axioms permanentCertificate
#print axioms temporaryCertificate


/-- Polynomial expansion used after multiplying the middle bound by w-u. -/
theorem middleExpansion (w k p v u : Int) :
    (w - u) * (-p - v * u) + k = v * u * u + (p - w * v) * u + k - w * p := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Coefficients after multiplying by the positive product of the three denominators. -/
def scaledA (a b c : F) : Int := a.num * b.den * c.den
def scaledB (a b c : F) : Int := b.num * a.den * c.den
def scaledC (a b c : F) : Int := c.num * a.den * b.den

/-- Exact evaluation of a*(n/d)²+b*(n/d)+c, with its denominator made explicit. -/
def quadAt (a b c : F) (n d : Int) : F :=
  frac (scaledA a b c * n * n + (scaledB a b c * d) * n + scaledC a b c * d * d)
    (a.den * b.den * c.den * d * d)

abbrev goodQuad (a b c : F) : Prop :=
  0 < a.den ∧ 0 < b.den ∧ 0 < c.den ∧ 0 < scaledA a b c ∧
  0 ≤ 4 * scaledA a b c * scaledC a b c - scaledB a b c * scaledB a b c

/-- The nonnegative discriminant remainder is a universal rational-input certificate. -/
theorem quadAtNonnegative (a b c : F) (n d : Int) (hd : 0 < d)
    (h : goodQuad a b c) : ele 0 (quadAt a b c n d) := by
  rcases h with ⟨ha, hb, hc, haa, hrem⟩
  have hp := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos ha hb) hc) hd) hd
  have hn := rationalQuadraticNonnegative _ _ _ n d haa hrem
  change (0 : Int) < 1 ∧ 0 < a.den * b.den * c.den * d * d ∧
    0 * (a.den * b.den * c.den * d * d) ≤
      (scaledA a b c * n * n + (scaledB a b c * d) * n + scaledC a b c * d * d) * 1
  exact ⟨by decide, hp, by simpa using hn⟩

def middleAt (p : Params) (s t0 h d : F) (n den : Int) : F :=
  quadAt (midV p s t0) (midB p s t0 h d) (midA0 p s t0 h d) n den

/-- Both permanent middle polynomials are nonnegative on every rational argument. -/
theorem permanentMiddleEverywhere (n den : Int) (hd : 0 < den) :
    ele 0 (middleAt permanent permanent.beta (tau permanent) (eta permanent) (carry permanent) n den) ∧
    ele 0 (middleAt permanent permanent.l (tau permanent) (eta permanent) (carry permanent) n den) := by
  constructor <;> apply quadAtNonnegative _ _ _ _ _ hd <;> unfold goodQuad <;> decide

/-- All three temporary middle polynomials are nonnegative on every rational argument. -/
theorem temporaryMiddleEverywhere (n den : Int) (hd : 0 < den) :
    ele 0 (middleAt temporary temporary.beta (tau temporary) (eta temporary) 0 n den) ∧
    ele 0 (middleAt temporary temporary.beta 0 temporary.e0 0 n den) ∧
    ele 0 (middleAt temporary temporary.l 0 temporary.e0 0 n den) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply quadAtNonnegative _ _ _ _ _ hd <;> unfold goodQuad <;> decide

#print axioms middleExpansion
#print axioms quadAtNonnegative
#print axioms permanentMiddleEverywhere
#print axioms temporaryMiddleEverywhere

end AffineRoutingTolls
