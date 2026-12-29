import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.AlgemeneBepalingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen

/-! # Hoofdelijke aansprakelijkheid van bestuurders (art. 2:11 en 6:7) -/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:11 met art. 6:7 lid 1: iemand die bestuurder is op de dag waarop
de besturende rechtspersoon aansprakelijk wordt, is voor het gehele bedrag
aanspreekbaar. Een bestuurder die pas later aantreedt is op deze grond niets
verschuldigd. -/
theorem art2_11_en_art6_7_geheleSchuld (d schuld : Nat) :
    let aansprakelijk := art2_9_aansprakelijk true true false
    (if art2_11_hoofdelijkeAansprakelijkheid aansprakelijk d d none then
      (VerdelingAansprakelijkheid.hoofdelijk).teVorderen schuld 2 else (0, 1)) = (schuld, 1) ∧
    (if art2_11_hoofdelijkeAansprakelijkheid aansprakelijk d (d + 1) none then
      (VerdelingAansprakelijkheid.hoofdelijk).teVorderen schuld 2 else (0, 1)) = (0, 1) := by
  simp [art2_9_aansprakelijk, art2_11_hoofdelijkeAansprakelijkheid, VerdelingAansprakelijkheid.teVorderen, show ¬ d + 1 ≤ d by omega]

end Wetgeving.BurgerlijkWetboek
