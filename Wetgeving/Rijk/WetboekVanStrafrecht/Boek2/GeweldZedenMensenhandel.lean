import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Wetboek van Strafrecht, Boek 2: gewelds- en zedendelicten en mensenhandel

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>
APV 3:7 lid 1 onder c en 3:9 lid 2 onder h noemen "een gewelds- of zedendelict of mensenhandel".

De APV kijkt terug naar oude veroordelingen, zonder termijn. Voor een feit van vóór 1 juli 2024 gelden daarom nog de artikelnummers van toen
(`tot1Juli2024`).

Het wetboek definieert "geweldsdelict" en "zedendelict" niet. Interpretatiekeuzes:

* zedendelict: een strafbepaling uit Titel XIV, sinds 1 juli 2024 "Seksuele misdrijven" en daarvoor "Misdrijven tegen de zeden";
* geweldsdelict: een misdrijf tegen het leven (art. 287–291), mishandeling (Titel XX) of een misdrijf
  waarvan de omschrijving geweld eist; noemt een artikel geweld als één van meer middelen, dan moet
  geweld of bedreiging met geweld bewezen zijn;
* mensenhandel: art. 273f, dat het feit zelf zo noemt.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Een artikel van Boek 2: nummer en eventuele letter. -/
structure Boek2Artikel where
  nummer : Nat
  letter : Option Char := none
  /-- De tweede letter, zoals in 254ba. -/
  tweedeLetter : Option Char := none
  deriving DecidableEq, Repr

/-- Een bewezen verklaard misdrijf uit Boek 2. -/
structure BewezenMisdrijf where
  artikel : Boek2Artikel
  /-- Geweld of bedreiging met geweld is bewezen. Art. 81: iemand bewusteloos of onmachtig maken
  staat gelijk met geweld. -/
  geweldOfBedreiging : Bool := false
  /-- Veroordeeld volgens de tekst van vóór 1 juli 2024, met de artikelnummers van toen. -/
  tot1Juli2024 : Bool := false
  deriving DecidableEq, Repr

/-- De strafbepalingen van Titel XIV. Art. 239, 244 en 254a (begrippen en bijkomende straffen) stellen geen eigen feit strafbaar. -/
def titelXIV : List Boek2Artikel :=
  [{ nummer := 240 }, { nummer := 241 }, { nummer := 242 }, { nummer := 243 }, { nummer := 245 }, { nummer := 246 }, { nummer := 247 },
   { nummer := 248 }, { nummer := 249 }, { nummer := 250 }, { nummer := 250, letter := some 'a' }, { nummer := 251 }, { nummer := 252 },
   { nummer := 253 }, { nummer := 253, letter := some 'a' }, { nummer := 254 }, { nummer := 254, letter := some 'b' },
   { nummer := 254, letter := some 'b', tweedeLetter := some 'a' }, { nummer := 254, letter := some 'c' },
   { nummer := 254, letter := some 'd' }]

/-- De strafbepalingen van Titel XIV tot 1 juli 2024. Art. 248 en 251 (verhoging en bijkomende straf) en 250a (toen al vervallen) stelden geen
eigen feit strafbaar. -/
def titelXIV_tot2024 : List Boek2Artikel :=
  [⟨239, none, none⟩, ⟨240, none, none⟩, ⟨240, some 'a', none⟩, ⟨240, some 'b', none⟩, ⟨240, some 'c', none⟩, ⟨242, none, none⟩, ⟨243, none, none⟩,
   ⟨244, none, none⟩, ⟨245, none, none⟩, ⟨246, none, none⟩, ⟨247, none, none⟩, ⟨248, some 'a', none⟩, ⟨248, some 'b', none⟩, ⟨248, some 'c', none⟩,
   ⟨248, some 'd', none⟩, ⟨248, some 'e', none⟩, ⟨248, some 'f', none⟩, ⟨249, none, none⟩, ⟨250, none, none⟩, ⟨252, none, none⟩, ⟨253, none, none⟩,
   ⟨254, none, none⟩, ⟨254, some 'a', none⟩]

/-- Zedendelict: een misdrijf uit Titel XIV. -/
def BewezenMisdrijf.zedendelict (m : BewezenMisdrijf) : Bool :=
  (if m.tot1Juli2024 then titelXIV_tot2024 else titelXIV).contains m.artikel

/-- Misdrijven die naar hun omschrijving altijd geweld tegen personen of goederen zijn: art. 117b, 141,
287–291, 300–303, 306, 382 en 385d. -/
def altijdGeweld : List Boek2Artikel :=
  [⟨117, some 'b', none⟩, ⟨141, none, none⟩, ⟨287, none, none⟩, ⟨288, none, none⟩, ⟨288, some 'a', none⟩, ⟨289, none, none⟩, ⟨290, none, none⟩, ⟨291, none, none⟩,
   ⟨300, none, none⟩, ⟨301, none, none⟩, ⟨302, none, none⟩, ⟨303, none, none⟩, ⟨306, none, none⟩, ⟨382, none, none⟩,
   ⟨385, some 'd', none⟩]

/-- Misdrijven waarvan (bedreiging met) geweld een bestanddeel of een van de middelen is. Art. 95–125
beschermen vergaderingen van staatsorganen en verkiezingen. Gelegenheid geven tot geweld (art. 141a)
en opruiing daartoe (art. 131, 132, 137d en 137e) tellen niet mee: daar is het geweld van een ander. -/
def mogelijkGeweld : List Boek2Artikel :=
  [⟨95, none, none⟩, ⟨95, some 'a', none⟩, ⟨121, none, none⟩, ⟨121, some 'a', none⟩, ⟨123, none, none⟩, ⟨123, some 'a', none⟩,
   ⟨124, some 'a', none⟩, ⟨125, none, none⟩,
   ⟨143, none, none⟩, ⟨145, none, none⟩, ⟨179, none, none⟩, ⟨180, none, none⟩, ⟨273, some 'f', none⟩, ⟨279, none, none⟩, ⟨281, none, none⟩, ⟨284, none, none⟩, ⟨285, none, none⟩, ⟨312, none, none⟩,
   ⟨317, none, none⟩, ⟨381, none, none⟩, ⟨385, some 'a', none⟩, ⟨385, some 'b', none⟩, ⟨395, none, none⟩]

/-- Zoals `mogelijkGeweld`, voor de artikelen die de Wet seksuele misdrijven raakte: verkrachting, aanranding, gedwongen ontucht met een derde en
tot drank dwingen. Nu noemt lid 2 van art. 241, 243 en 245 tot en met 250 dwang, geweld en bedreiging. -/
def mogelijkGeweld_zeden (tot1Juli2024 : Bool) : List Boek2Artikel :=
  if tot1Juli2024 then [{ nummer := 242 }, { nummer := 246 }, { nummer := 248, letter := some 'f' }, { nummer := 252 }]
  else [{ nummer := 151, letter := some 'f' }, { nummer := 241 }, { nummer := 243 }, { nummer := 245 }, { nummer := 246 }, { nummer := 247 },
    { nummer := 248 }, { nummer := 249 }, { nummer := 250 }]

/-- Geweldsdelict (interpretatie, zie boven). -/
def BewezenMisdrijf.geweldsdelict (m : BewezenMisdrijf) : Bool :=
  altijdGeweld.contains m.artikel ||
    ((mogelijkGeweld ++ mogelijkGeweld_zeden m.tot1Juli2024).contains m.artikel && m.geweldOfBedreiging)

/-- Mensenhandel: art. 273f. -/
def BewezenMisdrijf.mensenhandel (m : BewezenMisdrijf) : Bool := m.artikel == ⟨273, some 'f', none⟩

/-- Koppelpunt voor APV 3:7 lid 1 onder c en 3:9 lid 2 onder h. -/
def BewezenMisdrijf.geweldZedenOfMensenhandel (m : BewezenMisdrijf) : Bool :=
  m.geweldsdelict || m.zedendelict || m.mensenhandel

/-- Mishandeling telt altijd, dwang (art. 284) alleen met geweld of bedreiging daarmee, en diefstal
(art. 310) niet. -/
example : BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨300, none, none⟩, false, false⟩ = true ∧
    BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨284, none, none⟩, false, false⟩ = false ∧
    BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨284, none, none⟩, true, false⟩ = true ∧
    BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨310, none, none⟩, false, false⟩ = false := by decide

/-- Mensenhandel zonder geweld (bijvoorbeeld door misleiding) is geen gewelds- of zedendelict. De APV
moet het dus apart noemen. -/
theorem mensenhandel_apartNodig :
    BewezenMisdrijf.geweldsdelict ⟨⟨273, some 'f', none⟩, false, false⟩ = false ∧
    BewezenMisdrijf.zedendelict ⟨⟨273, some 'f', none⟩, false, false⟩ = false ∧
    BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨273, some 'f', none⟩, false, false⟩ = true := by decide

/-- **Wie een kind porno liet zien, was tot 1 juli 2024 een zedendelinquent en daarna niet meer.** Art. 240a verhuisde naar art. 151e, in de titel
over de openbare orde. Voor wraakporno ging het andersom: van art. 139h (openbare orde) naar art. 254ba. -/
theorem zedendelict_verhuisd :
    BewezenMisdrijf.zedendelict { artikel := { nummer := 240, letter := some 'a' }, tot1Juli2024 := true } = true ∧
    BewezenMisdrijf.zedendelict { artikel := { nummer := 151, letter := some 'e' } } = false ∧
    BewezenMisdrijf.zedendelict { artikel := { nummer := 139, letter := some 'h' }, tot1Juli2024 := true } = false ∧
    BewezenMisdrijf.zedendelict { artikel := { nummer := 254, letter := some 'b', tweedeLetter := some 'a' } } = true := by decide

/-- **Hetzelfde artikelnummer kan twee misdrijven zijn.** Art. 252 was iemand dronken maken en is nu beeldmateriaal van kindermisbruik. Alleen
het oude is met geweld een geweldsdelict. -/
theorem art252_tweeBetekenissen :
    BewezenMisdrijf.geweldsdelict { artikel := { nummer := 252 }, geweldOfBedreiging := true, tot1Juli2024 := true } = true ∧
    BewezenMisdrijf.geweldsdelict { artikel := { nummer := 252 }, geweldOfBedreiging := true } = false := by decide

end Wetgeving.WetboekVanStrafrecht
