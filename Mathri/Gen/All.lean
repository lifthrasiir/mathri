/-
Every certified function, in the order `mathri-emit` prints them. Add a generated module here.
-/
import Mathri.Gen.MathriSinfP3
import Mathri.Gen.MathriSinfP5
import Mathri.Gen.MathriSinfP3M32768

namespace Mathri.Gen

def all : List Mathri.Sin.CertifiedSin := [
  MathriSinfP3.certified,
  MathriSinfP5.certified,
  MathriSinfP3M32768.certified
]

end Mathri.Gen
