import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst

/-!
# Burgerlijk Wetboek Boek 7, titel 2: financiëlezekerheidsovereenkomsten (art. 7:51–7:55)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Zekerheid in geld, effecten of kredietvorderingen tussen professionele partijen. De titel zet een aantal regels over pand en overdracht uit Boek 3 opzij. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Waarover en tussen wie (art. 7:51 en 7:52) -/

/-- Een partij bij de overeenkomst (art. 7:52). -/
@[artikel "7:52" 1, artikel "7:52" 2]
inductive Zekerheidspartij where
  /-- Lid 1 a: een overheidsinstantie, met instellingen voor de overheidsschuld of met rekeningen voor klanten. -/
  | overheid
  /-- Lid 1 b: een centrale bank, de ECB, de BIB, een multilaterale ontwikkelingsbank, het IMF of de EIB. -/
  | centraleBank
  /-- Lid 1 c: een financiële onderneming onder toezicht, zoals een bank of verzekeraar. -/
  | financieleOnderneming
  /-- Lid 1 d: een centrale tegenpartij, afwikkelende instantie of verrekeningsinstituut (art. 212a Faillissementswet), of een vergelijkbare gereglementeerde instelling. -/
  | centraleTegenpartij
  /-- Lid 1 d: een trustee of vertegenwoordiger van onder meer obligatiehouders. `natuurlijkPersoon`: dan telt hij niet. -/
  | trustee (natuurlijkPersoon : Bool)
  /-- Iedere andere partij. -/
  | ander (p : Partij)
  deriving DecidableEq, Repr

vereist WetOpHetFinancieelToezicht art "1:1" voor Zekerheidspartij omdat "art. 7:51 onder f en 7:52 lid 1 onder c: wat een bank, beheerder, beleggingsinstelling, beleggingsonderneming, financiële instelling en verzekeraar is"
vereist Faillissementswet art "212a" voor Zekerheidspartij omdat "art. 7:52 lid 1 onder d: centrale tegenpartij, afwikkelende instantie en verrekeningsinstituut"

/-- Art. 7:52 lid 1: is dit een partij die de overeenkomst onder de titel kan brengen? -/
@[artikel "7:52" 1]
def Zekerheidspartij.gekwalificeerd : Zekerheidspartij → Bool
  | .overheid | .centraleBank | .financieleOnderneming | .centraleTegenpartij => true
  | .trustee natuurlijk => !natuurlijk
  | .ander _ => false

/-- Art. 7:52 lid 2: een natuurlijke persoon die niet in beroep of bedrijf handelt, dezelfde als de consument van Boek 6. -/
@[artikel "7:52" 2]
def Zekerheidspartij.particulier : Zekerheidspartij → Bool
  | .ander p => p.consument
  | _ => false

/-- Wat tot zekerheid dient (art. 7:51 onder d–f). -/
@[artikel "7:51"]
inductive Zekerheidsgoed where
  /-- d: een tegoed op een rekening of deposito. `opRekening`: contant geld is dat niet. -/
  | geld (opRekening : Bool)
  /-- e: aandelen, obligaties en andere verhandelbare effecten, met inbegrip van rechten van deelneming en geldmarktinstrumenten. `betalingsopdracht`: waardepapier dat een betalingsopdracht belichaamt, zoals een cheque. -/
  | effecten (verhandelbaar betalingsopdracht : Bool)
  /-- f: een vordering uit een lening van een bank. `debiteur`: wie het geld leende. -/
  | kredietvordering (leningVanBank : Bool) (debiteur : Partij)
  deriving DecidableEq, Repr

/-- Hoe zekerheid wordt gegeven (art. 7:51 onder a–c). -/
@[artikel "7:51"]
inductive Zekerheidsvorm where
  /-- b: overdracht als waarborg. -/ | overdracht
  /-- c: een pandrecht. -/ | pandrecht
  deriving DecidableEq, Repr

/-- Een overeenkomst om zekerheid te geven. -/
@[artikel "7:51", artikel "7:52" 1, artikel "7:52" 2]
structure Zekerheidsovereenkomst where
  vorm : Zekerheidsvorm
  goed : Zekerheidsgoed
  gever : Zekerheidspartij
  nemer : Zekerheidspartij
  deriving DecidableEq, Repr

namespace Zekerheidsovereenkomst

/-- Art. 7:51 onder d–f: is het een goed van deze titel? Een lening aan een particulier alleen als gever of nemer een centrale bank of een andere instelling van art. 7:52 lid 1 onder b is. -/
@[artikel "7:51"]
def goedTelt (z : Zekerheidsovereenkomst) : Bool := match z.goed with
  | .geld r => r
  | .effecten v b => v && !b
  | .kredietvordering bank debiteur => bank && (!debiteur.consument || z.gever == .centraleBank || z.nemer == .centraleBank)

/-- Art. 7:51 en 7:52: geldt titel 2? -/
@[artikel "7:51", artikel "7:52" 1, artikel "7:52" 2]
def titelGeldt (z : Zekerheidsovereenkomst) : Bool := z.goedTelt && (z.gever.gekwalificeerd || z.nemer.gekwalificeerd) && !z.gever.particulier && !z.nemer.particulier

end Zekerheidsovereenkomst

/-- **Een bank en een bedrijf kunnen dit samen afspreken, een bank en een particulier niet, en twee gewone bedrijven ook niet.** -/
theorem art7_52_bank (v : Zekerheidsvorm) : let bedrijf : Zekerheidspartij := .ander ⟨false, true⟩; let z (g n : Zekerheidspartij) : Zekerheidsovereenkomst := ⟨v, .effecten true false, g, n⟩
    (z bedrijf .financieleOnderneming).titelGeldt = true ∧ (z .financieleOnderneming bedrijf).titelGeldt = true ∧ (z (.ander ⟨true, false⟩) .financieleOnderneming).titelGeldt = false ∧ (z .financieleOnderneming (.ander ⟨true, false⟩)).titelGeldt = false ∧ (z bedrijf bedrijf).titelGeldt = false ∧
    (z (.ander ⟨true, true⟩) .financieleOnderneming).titelGeldt = true ∧ [Zekerheidspartij.overheid, .centraleBank, .centraleTegenpartij, .trustee false, .trustee true].map (fun n => (z bedrijf n).titelGeldt) = [true, true, true, true, false] := by cases v <;> decide

/-- **Hypotheekleningen aan particulieren kan een bank zo wel aan de centrale bank in zekerheid geven, maar niet aan een andere bank.** Een cheque, contant geld en een lening van een niet-bank tellen nooit. -/
theorem art7_51_hypotheken (v : Zekerheidsvorm) (d : Partij) : let particulier : Partij := ⟨true, false⟩; let z (g : Zekerheidsgoed) (n : Zekerheidspartij) : Zekerheidsovereenkomst := ⟨v, g, .financieleOnderneming, n⟩
    (z (.kredietvordering true particulier) .centraleBank).titelGeldt = true ∧ (z (.kredietvordering true particulier) .financieleOnderneming).titelGeldt = false ∧ (z (.kredietvordering true ⟨false, true⟩) .financieleOnderneming).titelGeldt = true ∧ (z (.kredietvordering false d) .centraleBank).titelGeldt = false ∧
    (Zekerheidsovereenkomst.mk v (.kredietvordering true particulier) .centraleBank .financieleOnderneming).titelGeldt = true ∧ (z (.effecten true true) .centraleBank).titelGeldt = false ∧ (z (.effecten false false) .centraleBank).titelGeldt = false ∧ (z (.geld false) .centraleBank).titelGeldt = false ∧ (z (.geld true) .centraleBank).titelGeldt = true := by
  cases v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Gebruiken wat is verpand (art. 7:51 onder g en 7:53) -/

/-- Geld of effecten, naar wat voor gelijkwaardigheid telt (art. 7:51 onder g). -/
@[artikel "7:51"]
inductive Zekerheidsstuk where
  | geld (bedrag : Nat) (valuta : String)
  /-- `soort`: de uitgevende instelling of debiteur met de emissie of categorie en de soort. -/
  | effecten (uitgever emissie soort : String) (nominaal : Nat) (valuta : String)
  /-- Iets anders, zoals wat voor aandelen in de plaats kwam bij een fusie. -/
  | ander (omschrijving : String)
  deriving DecidableEq, Repr

/-- Art. 7:51 onder g: is wat teruggaat gelijkwaardig? Hetzelfde bedrag in dezelfde valuta, of effecten van dezelfde uitgever, emissie, soort, valuta en nominale waarde. Andere goederen alleen bij effecten, als de overeenkomst dat na een gebeurtenis zoals een fusie zo regelt. -/
@[artikel "7:51"]
def Zekerheidsstuk.gelijkwaardig (gegeven terug : Zekerheidsstuk) (andersNaGebeurtenis : Bool := false) : Bool := gegeven == terug || match gegeven with
  | .effecten .. => andersNaGebeurtenis
  | _ => false

/-- **Dezelfde aandelen, niet dezelfde papieren**: gebruikte aandelen Alfa kunnen worden vervangen door andere aandelen Alfa, niet door aandelen Beta of door euro's. -/
theorem art7_51_g_aandelen (s : Zekerheidsstuk) : let a : Zekerheidsstuk := .effecten "Alfa" "2020" "gewoon" 1000 "EUR"
    a.gelijkwaardig a = true ∧ s.gelijkwaardig s = true ∧ a.gelijkwaardig (.effecten "Beta" "2020" "gewoon" 1000 "EUR") = false ∧ a.gelijkwaardig (.effecten "Alfa" "2020" "gewoon" 900 "EUR") = false ∧ a.gelijkwaardig (.geld 1000 "EUR") = false ∧ a.gelijkwaardig (.ander "aandelen AlfaBeta") true = true ∧
    (Zekerheidsstuk.geld 100 "EUR").gelijkwaardig (.geld 100 "USD") true = false ∧ (Zekerheidsstuk.geld 100 "EUR").gelijkwaardig (.geld 99 "EUR") = false := by
  refine ⟨by decide, by simp [Zekerheidsstuk.gelijkwaardig], by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Art. 7:53 lid 1 en 5: mag de nemer het verpande gebruiken of verkopen en de opbrengst houden? Als het is bedongen, bij een pandrecht onder deze titel, en nooit bij een kredietvordering. -/
@[artikel "7:53" 1, artikel "7:53" 5]
def Zekerheidsovereenkomst.magGebruiken (z : Zekerheidsovereenkomst) (bedongen : Bool) : Bool := z.titelGeldt && z.vorm == .pandrecht && bedongen && match z.goed with
  | .kredietvordering .. => false
  | _ => true

/-- Wat er gebeurt nadat de nemer het verpande gebruikte (art. 7:53 lid 2–4). -/
@[artikel "7:53" 2, artikel "7:53" 4]
structure Pandgebruik where
  /-- De dag waarop de overeenkomst werd gesloten. -/
  gesloten : Dag
  /-- De dag waarop de gewaarborgde vordering moet worden voldaan. -/
  voldoenOp : Dag
  /-- De dag waarop gelijkwaardige goederen zijn overgedragen. -/
  teruggegeven : Option Dag := none
  /-- Lid 4: de overeenkomst laat verrekening met de waarde toe. -/
  verrekenbeding : Bool := false
  /-- Lid 4: de dag waarop zich een executiegrond voordeed. -/
  executiegrond : Option Dag := none
  deriving DecidableEq, Repr

namespace Pandgebruik

/-- Art. 7:53 lid 4: de dag waarop de nemer in plaats van terug te geven kan verrekenen; `none`: niet bedongen. -/
@[artikel "7:53" 4]
def verrekenenVanaf (p : Pandgebruik) : Option Dag := if p.verrekenbeding then some (p.executiegrond.elim p.voldoenOp (min p.voldoenOp)) else none

/-- Art. 7:53 lid 2: schiet de nemer op dag `d` tekort in zijn plicht om gelijkwaardige goederen over te dragen? Uiterlijk op de dag waarop de vordering moet worden voldaan, tenzij hij kan verrekenen. -/
@[artikel "7:53" 2, artikel "7:53" 4]
def tekort (p : Pandgebruik) (d : Dag) : Bool := decide (p.voldoenOp < d) && !p.teruggegeven.any (· ≤ d) && !p.verrekenenVanaf.any (· ≤ d)

/-- Art. 7:53 lid 2: vanaf wanneer het pandrecht op de vervangende goederen geldt te zijn verkregen: de dag van de overeenkomst, niet die van de teruggave. `none`: nog niets verkregen. -/
@[artikel "7:53" 2]
def pandrechtSinds (p : Pandgebruik) : Option Dag := p.teruggegeven.map fun _ => p.gesloten

end Pandgebruik

/-- Art. 7:53 lid 3: de rang van de gever voor zijn vordering tot teruggave: een voorrecht op het geld en de effecten die de nemer heeft. `ontstaan`: de dag waarop zijn vordering ontstond. -/
@[artikel "7:53" 3]
def art7_53_lid3_rang (opGeldOfEffectenVanNemer : Bool) (ontstaan : Dag) : Voorranggrond := if opGeldOfEffectenVanNemer then .bijzonderVoorrecht ontstaan else .geen

/-- **De bank mag de verpande aandelen uitlenen als dat is afgesproken, en geeft op de vervaldag dezelfde soort terug.** Gaat de bank failliet, dan gaat de klant op haar geld en effecten voor gewone schuldeisers, maar na wie er een pandrecht op heeft. Leningen mag de bank zo niet gebruiken. -/
theorem art7_53_uitlenen (r : Zekerheidsrecht) (d : Dag) (b : Bool) : let z (g : Zekerheidsgoed) (v : Zekerheidsvorm) : Zekerheidsovereenkomst := ⟨v, g, .ander ⟨false, true⟩, .financieleOnderneming⟩; let p : Pandgebruik := { gesloten := 10, voldoenOp := 100 }
    (z (.effecten true false) .pandrecht).magGebruiken b = b ∧ (z (.geld true) .pandrecht).magGebruiken true = true ∧ (z (.kredietvordering true ⟨false, true⟩) .pandrecht).magGebruiken b = false ∧ (z (.effecten true false) .overdracht).magGebruiken b = false ∧
    p.tekort 100 = false ∧ p.tekort 101 = true ∧ { p with teruggegeven := some 101 }.tekort 101 = false ∧ { p with verrekenbeding := true }.tekort 101 = false ∧ { p with teruggegeven := some 102 }.tekort 101 = true ∧ { p with verrekenbeding := true, voldoenOp := 101 }.verrekenenVanaf = some 101 ∧ { p with verrekenbeding := true, executiegrond := some 50 }.verrekenenVanaf = some 50 ∧ { p with verrekenbeding := true, executiegrond := some 150 }.verrekenenVanaf = some 100 ∧
    { p with teruggegeven := some 90 }.pandrechtSinds = some 10 ∧ p.pandrechtSinds = none ∧ (art7_53_lid3_rang true d).gaatVoor .geen = true ∧ (Voorranggrond.pandOfHypotheek r).gaatVoor (art7_53_lid3_rang true d) = true ∧ art7_53_lid3_rang false d = .geen := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, art7_53_lid3_rang], rfl⟩

/-! ## Uitwinnen (art. 7:51 onder h en i en 7:54) -/

/-- Wat de nemer bij een executiegrond met het verpande wil doen (art. 7:54 lid 1–4). -/
@[artikel "7:54" 1, artikel "7:54" 2, artikel "7:54" 3, artikel "7:54" 4]
inductive Zekerheidsuitwinning where
  /-- Lid 1 a en lid 2: effecten verkopen op een markt of beurs. `viaTussenpersoon`: door een (bevoegde) tussenpersoon, volgens de gewone regels van die markt. -/
  | effectenVerkopen (opMarktOfBeurs viaTussenpersoon : Bool)
  /-- Lid 1 a en lid 3: effecten zelf houden en verrekenen. `waardeVanMarkt`: gewaardeerd naar een markt of beurs. -/
  | effectenToeEigenen (bedongen waardeVanMarkt : Bool)
  /-- Lid 1 b: geld verrekenen. -/
  | geldVerrekenen
  /-- Lid 1 c: de kredietvordering overdragen en de opbrengst verrekenen. -/
  | kredietvorderingOverdragen
  /-- Lid 4: de voorzieningenrechter bepaalde een andere wijze van verkoop. `bedongen`: de overeenkomst laat dat toe. -/
  | andereVerkoopDoorRechter (bedongen : Bool)
  /-- Lid 4: de voorzieningenrechter liet de effecten voor een bepaald bedrag aan de nemer, op diens eigen verzoek. -/
  | verblijfDoorRechter (bedongen opVerzoekNemer : Bool)
  deriving DecidableEq, Repr

/-- Wanneer de nemer mag uitwinnen (art. 7:51 onder h). -/
@[artikel "7:51"]
def art7_51_h_executiegrond (verzuim andereOmstandigheid volgensContractOfWet : Bool) : Bool := (verzuim || andereOmstandigheid) && volgensContractOfWet

/-- Past de uitwinning bij het goed? -/
@[artikel "7:54" 1]
def Zekerheidsuitwinning.pastBij (u : Zekerheidsuitwinning) (g : Zekerheidsgoed) : Bool := match u, g with
  | .geldVerrekenen, .geld _ | .kredietvorderingOverdragen, .kredietvordering .. => true
  | .geldVerrekenen, _ | .kredietvorderingOverdragen, _ => false
  | _, .effecten .. => true
  | _, _ => false

/-- Art. 7:54 lid 1–4: mag de nemer zo uitwinnen? `uitgesloten`: de overeenkomst nam deze bevoegdheid weg ("tenzij anders is bedongen"). Toe-eigenen mag alleen als het juist wel is bedongen (lid 3). -/
@[artikel "7:54" 1, artikel "7:54" 2, artikel "7:54" 3, artikel "7:54" 4]
def Zekerheidsovereenkomst.magUitwinnen (z : Zekerheidsovereenkomst) (executiegrond uitgesloten : Bool) (u : Zekerheidsuitwinning) : Bool :=
  z.titelGeldt && z.vorm == .pandrecht && executiegrond && !uitgesloten && u.pastBij z.goed && match u with
  | .effectenVerkopen markt tussenpersoon => markt && tussenpersoon
  | .effectenToeEigenen bedongen markt => bedongen && markt
  | .geldVerrekenen | .kredietvorderingOverdragen => true
  | .andereVerkoopDoorRechter b => b
  | .verblijfDoorRechter b v => b && v

/-- De bepalingen van Boek 3 over pand die hier niet gelden (art. 7:54 lid 5): artikel en leden; een lege lijst is het hele artikel. -/
@[artikel "7:54" 5]
def art7_54_lid5_nietVanToepassing : List (Nat × List Nat) := [(235, []), (248, [1, 2]), (249, []), (250, []), (251, []), (252, [])]

/-- Art. 7:54 lid 5: geldt deze bepaling van Boek 3 voor dit pandrecht? -/
@[artikel "7:54" 5]
def Zekerheidsovereenkomst.boek3Geldt (z : Zekerheidsovereenkomst) (artikel lid : Nat) : Bool := !(z.titelGeldt && z.vorm == .pandrecht && art7_54_lid5_nietVanToepassing.any fun (a, leden) => a == artikel && (leden.isEmpty || leden.contains lid))

/-- Wat een beding waard is waarmee de pandhouder zich het goed mag toe-eigenen: nietig volgens art. 3:235, geldig waar dat artikel niet geldt. -/
@[artikel "7:54" 3, artikel "7:54" 5]
def Zekerheidsovereenkomst.toeeigeningsbeding (z : Zekerheidsovereenkomst) : Geldigheid := if z.boek3Geldt 235 1 then art3_235_toeeigeningsbeding else .geldig

/-- **Een bank mag verpande effecten houden als dat is afgesproken; bij een gewoon pandrecht is zo'n afspraak nietig.** Zij hoeft de verkoop ook niet drie dagen vooraf aan te kondigen (art. 3:249). Van de opbrengst rekent zij af volgens art. 3:253, dat gewoon blijft gelden. -/
theorem art7_54_toeeigenen (e : Bool) : let z (n : Zekerheidspartij) : Zekerheidsovereenkomst := ⟨.pandrecht, .effecten true false, .ander ⟨false, true⟩, n⟩; let bank := z .financieleOnderneming; let gewoon := z (.ander ⟨false, true⟩)
    bank.toeeigeningsbeding = .geldig ∧ gewoon.toeeigeningsbeding = .nietig ∧ bank.magUitwinnen true false (.effectenToeEigenen true true) = true ∧ bank.magUitwinnen true false (.effectenToeEigenen false true) = false ∧ bank.magUitwinnen true false (.effectenToeEigenen true false) = false ∧
    gewoon.magUitwinnen true false (.effectenToeEigenen true true) = false ∧ bank.magUitwinnen e true (.effectenVerkopen true true) = false ∧ [235, 249, 250, 251, 252].map (bank.boek3Geldt · 1) = [false, false, false, false, false] ∧ [1, 2, 3].map (bank.boek3Geldt 248) = [false, false, true] ∧ bank.boek3Geldt 253 1 = true ∧ gewoon.boek3Geldt 249 1 = true := by
  cases e <;> decide

/-- **Verkopen moet via de beurs, tenzij de rechter iets anders bepaalt en dat was afgesproken.** Zonder executiegrond mag er niets, en bij overdracht hoeft er niets te worden uitgewonnen: de nemer is al rechthebbende. -/
theorem art7_54_verkopen (u : Zekerheidsuitwinning) (v w : Bool) : let z (g : Zekerheidsgoed) : Zekerheidsovereenkomst := ⟨.pandrecht, g, .ander ⟨false, true⟩, .financieleOnderneming⟩; let e : Zekerheidsgoed := .effecten true false
    (z e).magUitwinnen true false (.effectenVerkopen true true) = true ∧ (z e).magUitwinnen true false (.effectenVerkopen false true) = false ∧ (z e).magUitwinnen true false (.effectenVerkopen true false) = false ∧ (z e).magUitwinnen true false (.andereVerkoopDoorRechter v) = v ∧
    (z e).magUitwinnen true false (.verblijfDoorRechter true v) = v ∧ (z e).magUitwinnen true false (.verblijfDoorRechter false v) = false ∧ (z (.geld true)).magUitwinnen true false .geldVerrekenen = true ∧ (z (.geld true)).magUitwinnen true false (.effectenVerkopen true true) = false ∧ (z e).magUitwinnen true false .geldVerrekenen = false ∧
    (z (.kredietvordering true ⟨false, true⟩)).magUitwinnen true false .kredietvorderingOverdragen = true ∧ (z e).magUitwinnen (art7_51_h_executiegrond false false w) false u = false ∧ (z e).magUitwinnen (art7_51_h_executiegrond true false false) false u = false ∧ art7_51_h_executiegrond false true true = true ∧
    ({ z e with vorm := .overdracht } : Zekerheidsovereenkomst).magUitwinnen true false u = false := by
  refine ⟨rfl, rfl, rfl, by cases v <;> rfl, by cases v <;> rfl, by cases v <;> rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩ <;> simp [Zekerheidsovereenkomst.magUitwinnen, art7_51_h_executiegrond]

/-- Art. 7:51 onder i: het bedrag dat na verrekening overblijft: wat de nemer aan de gever moet betalen en wat de gever nog aan de nemer moet. Alleen het saldo is verschuldigd. -/
@[artikel "7:51", artikel "7:54" 1]
def art7_51_i_saldo (schuldGever waardeZekerheid : Nat) : Nat × Nat := (waardeZekerheid - schuldGever, schuldGever - waardeZekerheid)

/-- **Na verrekening is nooit meer dan één partij nog iets schuldig**, en wie te veel zekerheid gaf, krijgt het meerdere terug. -/
theorem art7_51_i_eenSaldo (s w : Nat) : ((art7_51_i_saldo s w).1 = 0 ∨ (art7_51_i_saldo s w).2 = 0) ∧ s + (art7_51_i_saldo s w).1 = w + (art7_51_i_saldo s w).2 := by
  simp only [art7_51_i_saldo]; omega

/-! ## Overdracht als waarborg (art. 7:55) -/

/-- Art. 7:55: de titel voor een overdracht als waarborg. Onder titel 2 geldt zij niet als overdracht tot zekerheid in de zin van art. 3:84 lid 3; daarbuiten wel. Bij een pandrecht is de strekking ook zekerheid, maar lid 3 raakt de vestiging niet. -/
@[artikel "7:55"]
def Zekerheidsovereenkomst.titel (z : Zekerheidsovereenkomst) : Overdrachtstitel := { totZekerheidOfZonderVermogensstrekking := !(z.titelGeldt && z.vorm == .overdracht) }

/-- Art. 7:55, tweede zin: gelden de regels over pand voor deze overeenkomst? Bij overdracht niet, ook niet overeenkomstig. -/
@[artikel "7:55"]
def Zekerheidsovereenkomst.pandregels (z : Zekerheidsovereenkomst) : Bool := z.vorm == .pandrecht

/-- **Wat Nederland sinds 1992 verbiedt, mag hier wel: iets overdragen als zekerheid.** Een bedrijf dat aandelen als waarborg aan zijn bank overdraagt, maakt die bank echt rechthebbende; draagt het ze over aan een ander bedrijf, dan is de overdracht ongeldig (art. 3:84 lid 3). In pand geven kan het ze ook aan dat andere bedrijf. -/
theorem art7_55_fiducia : let z (n : Zekerheidspartij) : Zekerheidsovereenkomst := ⟨.overdracht, .effecten true false, .ander ⟨false, true⟩, n⟩; let o (n : Zekerheidspartij) : Overdracht := { goed := .vordering .aanToonder, titel := (z n).titel, levering := .papier }
    (o .financieleOnderneming).geldig = true ∧ (o (.ander ⟨false, true⟩)).geldig = false ∧
    Overdracht.geldig { goed := .beperktRecht .pand (.vordering .aanToonder), handeling := .vestiging, titel := ({ z (.ander ⟨false, true⟩) with vorm := .pandrecht } : Zekerheidsovereenkomst).titel, levering := .papier } = true ∧ (z .financieleOnderneming).pandregels = false ∧ (Zekerheidsovereenkomst.mk .pandrecht (.effecten true false) .overheid .overheid).pandregels = true := by decide

end Wetgeving.BurgerlijkWetboek
