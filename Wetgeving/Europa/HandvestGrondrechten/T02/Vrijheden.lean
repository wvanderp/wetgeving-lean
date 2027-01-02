import Basis.Verwijzing
import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Internationaal.EVRM.H01.Levenssfeer

/-!
# Handvest van de grondrechten, art. 7, 8, 11, 16 en 52: privéleven, persoonsgegevens, meningsuiting en ondernemerschap

Bron: CELEX 12016P/TXT, Nederlandse tekst. <https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX%3A12016P%2FTXT>
-/

namespace Wetgeving.HandvestGrondrechten

/-- De vrijheden die bij heimelijk opnemen tegenover elkaar staan. -/
@[artikel "7", artikel "8" 1, artikel "11" 1, artikel "16"]
inductive Vrijheid where
  | priveleven | persoonsgegevens | meningsuiting | ondernemerschap
  deriving DecidableEq, Repr

/-- Art. 52 lid 1: een beperking moet bij wet, de wezenlijke inhoud eerbiedigen, noodzakelijk zijn en een erkend doel dienen. Zij geldt voor elk recht
uit het Handvest gelijk. -/
@[artikel "52" 1]
def art52_beperkingToegestaan (bijWet wezenlijkeInhoudIntact noodzakelijk erkendDoelOfRechtenAnderen : Bool) : Bool :=
  bijWet && wezenlijkeInhoudIntact && noodzakelijk && erkendDoelOfRechtenAnderen

/-- Art. 52 lid 3: met welk recht uit het EVRM correspondeert dit recht, zodat inhoud en reikwijdte ten minste gelijk zijn? Leeskeuze naar de woorden van de artikelen: het EVRM heeft geen eigen artikel over
persoonsgegevens of ondernemerschap. -/
@[artikel "7", artikel "8" 1, artikel "11" 1, artikel "16", artikel "52" 3]
def Vrijheid.inEVRM : Vrijheid → Option EVRM.Vrijheid
  | .priveleven => some .priveleven
  | .meningsuiting => some .meningsuiting
  | .persoonsgegevens | .ondernemerschap => none

/-- **Het privéleven heeft een ondergrens in het EVRM, de vrijheid van ondernemerschap niet.** Zonder wet mag de overheid in geen van beide ingrijpen. -/
theorem art52_ondergrens (i n d : Bool) (doel : EVRM.Inbreukdoel) : Vrijheid.ondernemerschap.inEVRM = none ∧
    Vrijheid.priveleven.inEVRM.map (EVRM.inbreukToegestaan · false n doel) = some (art52_beperkingToegestaan false i n d) := by
  simp [Vrijheid.inEVRM, EVRM.inbreukToegestaan, art52_beperkingToegestaan]

/-- Art. 8 lid 2: verwerking is eerlijk, voor bepaalde doeleinden, en "met toestemming van de betrokkene of op basis van een andere gerechtvaardigde
grondslag waarin de wet voorziet". -/
@[artikel "8" 2]
def art8_lid2_voldaan (eerlijk bepaaldDoel toestemmingOfAndereGrondslag : Bool) : Bool := eerlijk && bepaaldDoel && toestemmingOfAndereGrondslag

/-- **Wie geen grondslag heeft onder de AVG, schendt ook het grondrecht.** Welke grondslagen er zijn, staat in art. 6 AVG; het Handvest noemt alleen
toestemming bij naam. -/
theorem art8_zonderGrondslag (e d b u : Bool) (g : Option AVG.Grondslag) (h : AVG.rechtmatig g b u = false) :
    art8_lid2_voldaan e d (AVG.rechtmatig g b u) = false := by simp [art8_lid2_voldaan, h]

end Wetgeving.HandvestGrondrechten
