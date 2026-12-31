import Wetgeving.Rijk.RijkswetNederlanderschap.H01.Begrippen

/-!
# Rijkswet op het Nederlanderschap, hoofdstuk 4: verlening (naturalisatie)

Bron: zie `H01/Begrippen.lean`. Het inburgeringsvereiste (art. 8 lid 1 onder d) is een uitkomst van het Besluit
naturalisatietoets en hier invoer.

Interpretatiekeuze bij art. 8 lid 4: "tenzij het Nederlanderschap eerder is ingetrokken op grond van artikel 14, eerste
lid" hoort bij de staatloze, want juist die intrekking kan iemand staatloos maken (art. 14 lid 8). Naar de letter kan het
ook op de samenwoner slaan.
-/

namespace Wetgeving.RijkswetNederlanderschap

/-- De feiten over de verzoeker. Een periode "sinds" loopt onafgebroken door tot het verzoek. -/
@[artikel "8"]
structure Verzoeker where
  geboren : Datum
  /-- De dag van het verzoek. -/
  verzoek : Dag
  verbintenis : Option Verbintenis := none
  /-- Lid 1 onder b: er zijn bedenkingen tegen verblijf voor onbepaalde tijd. -/
  bedenkingenVerblijf : Bool := false
  /-- Lid 1 onder c: toelating en hoofdverblijf in het Koninkrijk. -/
  verblijfSinds : Option Dag := none
  /-- Lid 3: jaren toelating en hoofdverblijf in het Koninkrijk bij elkaar opgeteld. -/
  jarenVerblijfTotaal : Nat := 0
  /-- Lid 1 onder d. -/
  ingeburgerd : Bool := false
  /-- Lid 1 onder e. -/
  bereidTotVerbondenheid : Bool := false
  /-- Lid 2: ooit Nederlander of Nederlands onderdaan-niet-Nederlander. -/
  eerderNederlander : Bool := false
  /-- De grond waarop het Nederlanderschap verloren ging. -/
  verloren : Option Verliesgrond := none
  /-- Lid 2: echtgenoot van en samenwonend met een Nederlander. -/
  gehuwdSamenwonendSinds : Option Dag := none
  /-- Lid 2: als meerderjarige in het Koninkrijk geadopteerd, met minstens één Nederlandse ouder. -/
  alsMeerderjarigeGeadopteerd : Bool := false
  /-- Lid 4: ongehuwd in een duurzame relatie samenlevend met een ongehuwde Nederlander. -/
  duurzameRelatieSinds : Option Dag := none
  staatloos : Bool := false
  /-- Lid 5: door erkenning of wettiging kind van een Nederlander. -/
  erkendOfGewettigd : Bool := false
  /-- Lid 5: dagen verzorging en opvoeding door die Nederlander, na de erkenning en tot de meerderjarigheid. -/
  verzorgdeDagen : Nat := 0
  /-- Art. 9 lid 1 onder c: hoofdverblijf in het land waarvan hij onderdaan is. -/
  hoofdverblijfInEigenLand : Bool := false
  afstand : Afstandseis := {}
  deriving DecidableEq, Repr

/-- Art. 8 lid 2: de verblijfstermijn geldt niet. -/
@[artikel "8" 2]
def art8_lid2_geenTermijn (v : Verzoeker) : Bool :=
  v.eerderNederlander || jarenVol v.gehuwdSamenwonendSinds 3 v.verzoek || v.alsMeerderjarigeGeadopteerd

/-- Art. 8 lid 1 onder c en lid 3–5: de termijnen die voor de verzoeker gelden, in jaren, met de dagen die eraf gaan. -/
@[artikel "8" 1, artikel "8" 3, artikel "8" 4, artikel "8" 5]
def art8_termijnen (v : Verzoeker) : List (Nat × Nat) :=
  [(5, 0)] ++
  (if 10 ≤ v.jarenVerblijfTotaal then [(2, 0)] else []) ++
  (if jarenVol v.duurzameRelatieSinds 3 v.verzoek || (v.staatloos && v.verloren != some .art14_lid1)
    then [(3, 0)] else []) ++
  (if v.erkendOfGewettigd then [(3, v.verzorgdeDagen)] else [])

/-- Art. 8 lid 1 onder c: voldaan als een van de termijnen vol is; de gunstigste telt. -/
@[artikel "8" 1]
def art8_lid1_c_verblijf (v : Verzoeker) : Bool :=
  art8_lid2_geenTermijn v ||
    (art8_termijnen v).any fun (jaren, eraf) => jarenVol v.verblijfSinds jaren (v.verzoek + eraf)

/-- Vijf jaar verblijf is altijd genoeg. -/
theorem art8_lid1_c_vijfJaar (v : Verzoeker) (h : jarenVol v.verblijfSinds 5 v.verzoek = true) :
    art8_lid1_c_verblijf v = true := by simp [art8_lid1_c_verblijf, art8_termijnen, h]

/-- Art. 8 lid 1: komt de verzoeker in aanmerking? -/
@[artikel "8" 1]
def art8_inAanmerking (v : Verzoeker) : Bool :=
  art1_lid1_b_meerderjarig v.geboren v.verbintenis v.verzoek && !v.bedenkingenVerblijf && art8_lid1_c_verblijf v &&
    v.ingeburgerd && v.bereidTotVerbondenheid

vereist BesluitNaturalisatietoets art "2" voor art8_inAanmerking omdat "lid 1 onder d: wanneer iemand als ingeburgerd geldt"

/-! ## Art. 9: afwijzing -/

/-- Gedrag van de verzoeker. -/
@[artikel "9" 1, artikel "9" 2]
structure Gedrag where
  /-- Lid 1 onder a: ernstige vermoedens van gevaar. -/
  gevaar : Bool := false
  /-- Lid 2: in de tien jaren voor het verzoek veroordeeld wegens een feit tegen de veiligheid van het Koninkrijk, of tot
  minstens vijf jaar gevangenisstraf wegens een ander feit. -/
  zwareVeroordelingInTienJaar : Bool := false
  deriving DecidableEq, Repr

/-- Verlies als minderjarige, volgens art. 16 lid 1. -/
def Verliesgrond.art16Lid1 : Verliesgrond → Bool
  | .art16_lid1_a | .art16_lid1_b | .art16_lid1_c | .art16_lid1_d | .art16_lid1_e => true
  | _ => false

/-- Art. 9 lid 1 onder a en lid 2: afwijzing op gedrag. Wie het Nederlanderschap als minderjarige verloor, kan alleen op
een zware veroordeling worden afgewezen. -/
@[artikel "9" 1, artikel "9" 2]
def art9_afwijzingGedrag (verloren : Option Verliesgrond) (g : Gedrag) : Bool :=
  g.gevaar && (!verloren.any (·.art16Lid1) || g.zwareVeroordelingInTienJaar)

/-- Art. 9 lid 1 onder c: wie onder art. 8 lid 2 valt, mag niet wonen in het land waarvan hij onderdaan is. -/
@[artikel "9" 1]
def art9_lid1_c_afwijzing (v : Verzoeker) : Bool := art8_lid2_geenTermijn v && v.hoofdverblijfInEigenLand

/-- Art. 7–9 en 14 lid 5: het Nederlanderschap wordt verleend. -/
@[artikel "7" 1, artikel "9"]
def art7_9_verlening (v : Verzoeker) (g : Gedrag) : Bool :=
  art8_inAanmerking v && !art9_afwijzingGedrag v.verloren g && !v.afstand.weigering && !art9_lid1_c_afwijzing v &&
    !art14_lid5_uitgesloten v.verloren

/-- Drie jaar getrouwd met een Nederlander en samenwonend in een derde land: geen verblijf in Nederland nodig. In het land
waarvan de verzoeker onderdaan is, wordt hetzelfde verzoek afgewezen. -/
example : let v : Verzoeker :=
      { geboren := ⟨1990, 1, 1⟩, verzoek := Datum.nr ⟨2024, 2, 9⟩, gehuwdSamenwonendSinds := some (Datum.nr ⟨2020, 6, 1⟩)
        ingeburgerd := true, bereidTotVerbondenheid := true
        afstand := { andereNationaliteit := true, gehuwdMetNederlander := true } }
    art7_9_verlening v {} = true ∧ art7_9_verlening { v with hoofdverblijfInEigenLand := true } {} = false := by
  decide +kernel

/-- Vier jaar hier: te kort, behalve voor een staatloze. Ontstond de staatloosheid door intrekking wegens bedrog, dan
geldt weer vijf jaar. -/
example : let v : Verzoeker := { geboren := ⟨1990, 1, 1⟩, verzoek := Datum.nr ⟨2024, 2, 9⟩
                                 verblijfSinds := some (Datum.nr ⟨2020, 2, 1⟩) }
    art8_lid1_c_verblijf v = false ∧ art8_lid1_c_verblijf { v with staatloos := true } = true ∧
      art8_lid1_c_verblijf { v with staatloos := true, verloren := some .art14_lid1 } = false := by decide +kernel

/-- Art. 9 lid 4: de laatste dag om te beslissen: een jaar, en hooguit tweemaal zes maanden langer. -/
@[artikel "9" 4]
def art9_lid4_uiterlijk (begin : Dag) (aanhoudingen : Nat) : Dag :=
  Kalender.maandenLater begin (12 + 6 * min aanhoudingen 2)

/-- De eisen waarvan bij verlening sprake is. -/
@[artikel "10"]
inductive Verleningseis where
  | meerderjarig | geenBedenkingen | verblijf | ingeburgerd | verbondenheid
  | geenGevaar | afstand | nietInEigenLand | termijnArt11
  deriving DecidableEq, Repr

/-- Art. 10: waarvan in bijzondere gevallen kan worden afgeweken, de Raad van State van het Koninkrijk gehoord. -/
@[artikel "10"]
def art10_afwijkingMogelijk : Verleningseis → Bool
  | .meerderjarig | .verblijf | .ingeburgerd | .nietInEigenLand | .termijnArt11 => true
  | .geenBedenkingen | .verbondenheid | .geenGevaar | .afstand => false

/-! ## Art. 11: kinderen -/

/-- Een niet-Nederlands kind waarvoor medeverlening of latere verlening wordt gevraagd. -/
@[artikel "11"]
structure Kind where
  geboren : Datum
  verbintenis : Option Verbintenis := none
  verblijfSinds : Option Dag := none
  verblijfOnbepaaldSinds : Option Dag := none
  /-- Lid 3–5: stemt uitdrukkelijk in. -/
  stemtIn : Bool := false
  bereidTotVerbondenheid : Bool := false
  verloren : Option Verliesgrond := none
  gedrag : Gedrag := {}
  /-- Lid 6: hoort feitelijk bij het gezin van de ouder en woont niet in het land waarvan het onderdaan is. -/
  inGezinNietInEigenLand : Bool := false
  deriving DecidableEq, Repr

/-- Art. 11 lid 3–5: de extra eisen vanaf zestien jaar. -/
def Kind.eisenVanafZestien (k : Kind) : Bool :=
  k.stemtIn && k.bereidTotVerbondenheid && !art9_afwijzingGedrag k.verloren k.gedrag

/-- Toelating voor onbepaalde tijd en hoofdverblijf sinds het verzoek. -/
def Kind.onbepaaldSindsVerzoek (k : Kind) (verzoek : Dag) : Bool :=
  k.verblijfOnbepaaldSinds.any fun s => decide (s ≤ verzoek)

/-- Art. 11 lid 6: de verblijfseisen vervallen als de ouder in het buitenland woont en via art. 8 lid 2 Nederlander wordt. -/
@[artikel "11" 6]
def art11_lid6_vrijgesteld (k : Kind) (ouderInBuitenland ouderViaArt8Lid2 : Bool) : Bool :=
  ouderInBuitenland && ouderViaArt8Lid2 && k.inGezinNietInEigenLand

/-- Art. 11 lid 1–3: het verzoek tot medeverlening wordt ingewilligd. `vrijgesteld` is de uitkomst van lid 6. -/
@[artikel "11" 1, artikel "11" 2, artikel "11" 3]
def art11_medeverlening (k : Kind) (verzoek : Dag) (vrijgesteld : Bool) : Bool :=
  !art1_lid1_b_meerderjarig k.geboren k.verbintenis verzoek && (vrijgesteld || k.onbepaaldSindsVerzoek verzoek) &&
    (!oud k.geboren 16 verzoek || ((vrijgesteld || jarenVol k.verblijfSinds 3 verzoek) && k.eisenVanafZestien))

/-- Art. 11 lid 4: het minderjarige kind dat niet deelde, doet later zelf een verzoek. `ouderVerklaring` is de dag van de
optieverklaring of het verzoek van de ouder; wie daarna is geboren, hoeft geen drie jaar te wachten. -/
@[artikel "11" 4]
def art11_lid4_verlening (k : Kind) (verzoek ouderVerklaring : Dag) : Bool :=
  !art1_lid1_b_meerderjarig k.geboren k.verbintenis verzoek && k.onbepaaldSindsVerzoek verzoek &&
    (decide (ouderVerklaring < k.geboren.nr) || jarenVol k.verblijfSinds 3 verzoek) &&
    (!oud k.geboren 16 verzoek || k.eisenVanafZestien)

/-- Art. 11 lid 5: het kind dat minderjarig was bij de verklaring of het verzoek van de ouder, maar niet deelde omdat het
meerderjarig werd. De drie jaren moeten voor de meerderjarigheid zijn begonnen; `instemming` eist de wet hier niet. -/
@[artikel "11" 5]
def art11_lid5_verlening (k : Kind) (verzoek ouderVerklaring : Dag) : Bool :=
  !art1_lid1_b_meerderjarig k.geboren k.verbintenis ouderVerklaring &&
    art1_lid1_b_meerderjarig k.geboren k.verbintenis verzoek && k.onbepaaldSindsVerzoek verzoek &&
    jarenVol k.verblijfSinds 3 verzoek &&
    (k.verblijfSinds.any fun s => !art1_lid1_b_meerderjarig k.geboren k.verbintenis s) &&
    k.bereidTotVerbondenheid && !art9_afwijzingGedrag k.verloren k.gedrag

/-- Art. 11 lid 8: een adoptiefouder telt als ouder bij een sterke adoptie volgens het internationaal privaatrecht. -/
@[artikel "11" 8]
def art11_lid8_adoptiefouder (volgensInternationaalPrivaatrecht betrekkingenVerbroken : Bool) : Bool :=
  volgensInternationaalPrivaatrecht && betrekkingenVerbroken

/-- Twee kinderen met pas een vaste verblijfsvergunning: dat van tien deelt, dat van zestien moet eerst drie jaar hier zijn. -/
example : let v := Datum.nr ⟨2024, 2, 9⟩
    let k : Kind := { geboren := ⟨2014, 1, 1⟩, verblijfSinds := some (Datum.nr ⟨2022, 1, 1⟩)
                      verblijfOnbepaaldSinds := some (Datum.nr ⟨2024, 1, 1⟩), stemtIn := true
                      bereidTotVerbondenheid := true }
    art11_medeverlening k v false = true ∧
      art11_medeverlening { k with geboren := ⟨2008, 1, 1⟩ } v false = false := by decide +kernel

/-- Art. 6 lid 6 (optie) en art. 12 lid 1 (verlening): heeft iemand geen geslachtsnaam of voornaam, of staat de juiste spelling niet vast, dan wordt die in
overleg met hem vastgesteld. -/
@[artikel "6" 6, artikel "12" 1]
def naamVastgesteld (geenNaam spellingOnzeker : Bool) : Bool := geenNaam || spellingOnzeker

/-- Art. 6 lid 6 (optie) en art. 12 lid 2, eerste deel (verlening): de naam wordt zo nodig overgebracht in de lettertekens die in het Koninkrijk gebruikelijk
zijn. -/
@[artikel "6" 6, artikel "12" 2]
def naamOvergebracht (andereLettertekens : Bool) : Bool := andereLettertekens

/-- Art. 12 lid 2: de naam wordt gewijzigd als dat voor de inburgering van belang is en de verzoeker toestemt. -/
@[artikel "12" 2]
def art12_lid2_naamswijziging (belangInburgering toestemming : Bool) : Bool := belangInburgering && toestemming

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- Wie vijf jaar hier woont, is ingeburgerd en bereid tot verbondenheid. -/
def voorbeeldverzoeker : Verzoeker :=
  { geboren := ⟨1990, 1, 1⟩, verzoek := Datum.nr ⟨2026, 9, 8⟩, verblijfSinds := some (Datum.nr ⟨2021, 9, 8⟩), ingeburgerd := true, bereidTotVerbondenheid := true }

/-- **Aan alle eisen tegelijk moet zijn voldaan.** Vijf jaar op de dag af is genoeg, een dag korter niet. Gevaar, een andere nationaliteit die iemand niet opgeeft en een eerdere intrekking wegens een
misdrijf houden het verzoek elk alleen al tegen. -/
theorem art7_9_elkeEis : art7_9_verlening voorbeeldverzoeker {} = true ∧
    [{ voorbeeldverzoeker with verblijfSinds := some (Datum.nr ⟨2021, 9, 9⟩) }, { voorbeeldverzoeker with ingeburgerd := false }, { voorbeeldverzoeker with bereidTotVerbondenheid := false },
      { voorbeeldverzoeker with bedenkingenVerblijf := true }, { voorbeeldverzoeker with geboren := ⟨2010, 1, 1⟩ }, { voorbeeldverzoeker with afstand := { andereNationaliteit := true } },
      { voorbeeldverzoeker with verloren := some .art14_lid2 }].any (art7_9_verlening · {}) = false ∧ art7_9_verlening voorbeeldverzoeker { gevaar := true } = false := by decide +kernel

/-- **Wie als kind het Nederlanderschap verloor, wordt alleen na een zware veroordeling geweigerd.** Een vermoeden van gevaar is dan niet genoeg. -/
theorem art9_lid2_alsKindVerloren (z : Bool) : art7_9_verlening { voorbeeldverzoeker with verloren := some .art16_lid1_d } { gevaar := true, zwareVeroordelingInTienJaar := z } = !z := by
  cases z <;> decide +kernel

/-- Beslissen kan een jaar duren, met twee aanhoudingen twee jaar, en een derde aanhouding helpt niet. -/
theorem art9_lid4_hoogstensTweeJaar : [0, 1, 2, 3].map (art9_lid4_uiterlijk (Datum.nr ⟨2026, 3, 1⟩)) =
    [Datum.nr ⟨2027, 3, 1⟩, Datum.nr ⟨2027, 9, 1⟩, Datum.nr ⟨2028, 3, 1⟩, Datum.nr ⟨2028, 3, 1⟩] := by decide +kernel

/-- **Een kind vergeten kost drie jaar.** Een kind van tien dat hier twee jaar woont, deelt meteen als de ouder het meevraagt. Vraagt het later zelf, dan moet het drie jaar verblijf hebben, tenzij het pas na het
verzoek van de ouder is geboren. -/
theorem art11_kindVergeten : let v := Datum.nr ⟨2026, 9, 8⟩
    let k : Kind := { geboren := ⟨2016, 1, 1⟩, verblijfSinds := some (Datum.nr ⟨2024, 9, 1⟩), verblijfOnbepaaldSinds := some (Datum.nr ⟨2026, 1, 1⟩) }
    art11_medeverlening k v false = true ∧ art11_lid4_verlening k v (Datum.nr ⟨2025, 1, 1⟩) = false ∧
      art11_lid4_verlening { k with verblijfSinds := some (Datum.nr ⟨2023, 9, 8⟩) } v (Datum.nr ⟨2025, 1, 1⟩) = true ∧
      art11_lid4_verlening { k with geboren := ⟨2025, 6, 1⟩ } v (Datum.nr ⟨2025, 1, 1⟩) = true := by decide +kernel

/-- **Achttien geworden tijdens de procedure van de ouder is geen ramp**, als het verblijf maar voor de achttiende verjaardag begon. Wie bij het verzoek van de ouder al achttien was, valt erbuiten. -/
theorem art11_lid5_nietGedeeld : let v := Datum.nr ⟨2026, 9, 8⟩
    let k : Kind := { geboren := ⟨2007, 6, 1⟩, verblijfSinds := some (Datum.nr ⟨2023, 1, 1⟩), verblijfOnbepaaldSinds := some (Datum.nr ⟨2026, 1, 1⟩), bereidTotVerbondenheid := true }
    art11_lid5_verlening k v (Datum.nr ⟨2024, 1, 1⟩) = true ∧ art11_lid5_verlening k v (Datum.nr ⟨2025, 6, 1⟩) = false ∧
      art11_lid5_verlening { k with geboren := ⟨2004, 12, 1⟩ } v (Datum.nr ⟨2022, 1, 1⟩) = false ∧ art11_lid5_verlening { k with bereidTotVerbondenheid := false } v (Datum.nr ⟨2024, 1, 1⟩) = false := by decide +kernel

/-- **Een gezin in het buitenland kan samen Nederlander worden.** Woont de ouder daar en geldt voor hem geen verblijfstermijn, dan hoeft het kind hier ook niet te wonen, mits het bij het gezin hoort en niet in
zijn eigen land woont. -/
theorem art11_lid6_gezinBuitenland (b a g : Bool) : let k : Kind := { geboren := ⟨2016, 1, 1⟩, inGezinNietInEigenLand := g }
    art11_medeverlening k (Datum.nr ⟨2026, 9, 8⟩) (art11_lid6_vrijgesteld k b a) = (b && a && g) := by cases b <;> cases a <;> cases g <;> decide +kernel

/-- Een zwakke adoptie maakt de adoptiefouder hier geen ouder, en een nieuwe naam kan niet tegen iemands zin. -/
theorem art11_lid8_art12_elkeEis (a b : Bool) : (art11_lid8_adoptiefouder a b = true ↔ a = true ∧ b = true) ∧ (art12_lid2_naamswijziging a b = true ↔ a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

/-- **De Koning kan van vijf eisen afwijken, van vier niet.** Gevaar, bedenkingen tegen het verblijf, de verbondenheid en de afstand staan vast, hoe bijzonder het geval ook is. -/
theorem art10_vasteEisen (e : Verleningseis) : art10_afwijkingMogelijk e = false ↔ e = .geenBedenkingen ∨ e = .verbondenheid ∨ e = .geenGevaar ∨ e = .afstand := by cases e <;> decide

end Wetgeving.RijkswetNederlanderschap
