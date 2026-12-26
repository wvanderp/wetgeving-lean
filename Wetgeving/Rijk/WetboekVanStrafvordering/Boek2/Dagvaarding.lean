import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.UitdrukkingenStrafrecht
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Slachtoffer

/-!
# Wetboek van Strafvordering, Boek 2, titel V: de zaak aanhangig maken (art. 258–267)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Artikelnr)

/-- Art. 258 lid 1: het rechtsgeding begint met de betekening van de dagvaarding aan de verdachte. -/
@[artikel "258" 1]
def art258_aangevangen (betekend : Option Dag) (nu : Dag) : Bool := betekend.any (fun d => decide (d ≤ nu))

/-- Wie de voorzitter vóór de zitting kan laten meebrengen (art. 258 lid 2). -/
@[artikel "258" 2]
inductive TeBrengen where
  | verdachte
  /-- `waarschijnlijkAfwezig`: aannemelijk is dat hij niet komt. -/
  | getuige (waarschijnlijkAfwezig : Bool)
  | slachtoffer
  deriving DecidableEq, Repr

/-- Art. 258 lid 2: de voorzitter bepaalt de zittingsdag en kan persoonlijke verschijning, medebrenging, onderzoek en stukken bevelen. -/
@[artikel "258" 2]
def TeBrengen.medebrengingMogelijk : TeBrengen → Bool
  | .verdachte => true
  | .getuige waarschijnlijkAfwezig => waarschijnlijkAfwezig
  | .slachtoffer => false

/-- Art. 258 lid 3 en 303 lid 1: bij meer dan drie sprekers die het niet eens worden, kiest de voorzitter er drie. -/
@[artikel "258" 3, artikel "303" 1]
def art258_sprekers (nabestaanden : Nat) (eens : Bool) : Nat := if eens then nabestaanden else min nabestaanden 3

/-- **Zijn de nabestaanden het onderling eens, dan noemt art. 258 lid 3 geen maximum**; de grens van drie geldt pas bij onenigheid. -/
theorem art258_geenMaximumBijEens (n : Nat) : art258_sprekers n true = n := rfl

/-- Art. 259: voegen als er verband is of het om dezelfde persoon gaat, in het belang van het onderzoek. -/
@[artikel "259"]
def art259_voegen (verband zelfdePersoon belangOnderzoek : Bool) : Bool := (verband || zelfdePersoon) && belangOnderzoek

/-- Art. 260 lid 1 en 2: wie móét de officier laten oproepen? Een tolk bij gebrekkig Nederlands, en een spreekgerechtigde die dat schriftelijk
vraagt. -/
@[artikel "260" 1, artikel "260" 2]
def art260_moetOproepen (tolkNodig spreekrechtSchriftelijkVerzocht : Bool) : Bool := tolkNodig || spreekrechtSchriftelijkVerzocht

/-! ## De inhoud van de dagvaarding (art. 260 lid 3–6, 261 en 261a) -/

/-- Wat in een dagvaarding staat. -/
@[artikel "261" 1, artikel "261" 2]
structure Tenlastelegging where
  opgaveFeit : Bool
  tijd : Bool
  plaats : Bool
  /-- De wettelijke voorschriften waarbij het feit strafbaar is gesteld. -/
  voorschriften : Bool
  omstandigheden : Bool
  deriving DecidableEq, Repr

/-- Art. 261 lid 1 en 2: voldoet de opgave aan de gewone eisen? -/
@[artikel "261" 1, artikel "261" 2]
def Tenlastelegging.volledig (t : Tenlastelegging) : Bool := t.opgaveFeit && t.tijd && t.plaats && t.voorschriften && t.omstandigheden

/-- Art. 261 lid 3: na de uiterste termijn van voorlopige hechtenis volstaat de omschrijving uit het bevel. Die wordt op de zitting alsnog
aangevuld (art. 314a). -/
@[artikel "261" 3]
def Tenlastelegging.voldoet (t : Tenlastelegging) (hechtenisOpMaximum omschrijvingUitBevel : Bool) : Bool :=
  t.volledig || (hechtenisOpMaximum && omschrijvingUitBevel)

/-- Art. 261a: is een feit ten laste gelegd als schending van de geweldsinstructie (art. 372 Sr), dan niet ook als ander misdrijf. -/
@[artikel "261a"]
def art261a_cumulatie (onderArt372 ookAnderMisdrijf : Bool) : Bool := !(onderArt372 && ookAnderMisdrijf)

/-- Wat bij de dagvaarding aan de verdachte wordt meegedeeld (art. 260 lid 3, 4 en 5). -/
@[artikel "260" 3, artikel "260" 4, artikel "260" 5]
structure Bijvoegsels where
  opgaveGetuigen : Bool
  gewezenOpOproeprecht : Bool
  /-- Lid 4, sinds 1 juli 2024: gewezen op art. 258a en 278 lid 2 en 3, over verplicht verschijnen en medebrenging. -/
  gewezenOpVerschijningsplicht : Bool
  /-- De vertaling of mededeling in een begrijpelijke taal. -/
  begrijpelijkeTaal : Bool
  deriving DecidableEq, Repr

@[artikel "260" 3, artikel "260" 4, artikel "260" 5]
def Bijvoegsels.inOrde (b : Bijvoegsels) (beheerstNederlandsOnvoldoende : Bool) : Bool :=
  b.opgaveGetuigen && b.gewezenOpOproeprecht && b.gewezenOpVerschijningsplicht && (!beheerstNederlandsOnvoldoende || b.begrijpelijkeTaal)

/-- Art. 260 lid 6: een jongvolwassene voor wie de officier jeugdstrafrecht (art. 77c Sr) gaat vorderen, moet zelf komen. -/
@[artikel "260" 6]
def art260_moetVerschijnen (leeftijdBijMisdrijf : Nat) (voornemen77c : Bool) : Bool :=
  decide (18 ≤ leeftijdBijMisdrijf) && decide (leeftijdBijMisdrijf < 23) && voornemen77c

/-! ## Verplicht verschijnen (art. 258a) -/

/-- Art. 258a lid 1 onder b: misdrijven zonder spreekrecht waarbij de gedetineerde verdachte toch moet komen: openlijk geweld (141 lid 1 en 2 onder 1°),
dronken maken met zwaar letsel (151f lid 2), wederspannigheid (181, 182 lid 1 en 2 onder 1°), een seksuele voorstelling met een kind bijwonen (253),
kinderdoodslag (290), afbreking van zwangerschap (296 lid 1 en 2) en mishandeling met voorbedachten rade (301 lid 1). Bij art. 181 Sr noemt de wet "het eerste
en tweede lid", maar dat artikel heeft geen leden; gelezen als onder 1° en 2°. -/
@[artikel "258a" 1]
def art258a_onderB (a : Artikelnr) (lid onderdeel : Nat) : Bool :=
  srs!"253, 290".bevat a || (srs!"141, 182, 301".bevat a && lid == 1) || (srs!"141, 182".bevat a && lid == 2 && onderdeel == 1) ||
    (srs!"151f".bevat a && lid == 2) || (srs!"181".bevat a && (onderdeel == 1 || onderdeel == 2)) || (srs!"296".bevat a && (lid == 1 || lid == 2))

/-- Waarom de verdachte vastzit op de dag van de zitting (art. 258a lid 1). -/
@[artikel "258a" 1]
inductive Detentie where
  | geen
  /-- Voorlopige hechtenis in verband met deze zaak. -/
  | voorlopigeHechtenis (geschorst : Bool)
  /-- Detentie in verband met een andere zaak. -/
  | andereZaak
  deriving DecidableEq, Repr

/-- Art. 258a lid 1: zit hij vast in de zin van dit artikel? -/
@[artikel "258a" 1]
def Detentie.vast : Detentie → Bool
  | .geen => false
  | .voorlopigeHechtenis geschorst => !geschorst
  | .andereZaak => true

/-- Wat bepaalt of de verdachte in persoon moet verschijnen (art. 258a). -/
@[artikel "258a" 1, artikel "258a" 2]
structure Verschijningsplicht where
  detentie : Detentie := .geen
  /-- Op deze zitting wordt de zaak inhoudelijk behandeld. -/
  inhoudelijk : Bool := true
  /-- Het misdrijf van lid 1: genoemd in art. 51e lid 1 of onder b. -/
  misdrijf : Bool := false
  /-- Lid 2: de voorzitter besliste dat hij niet hoeft te komen, wegens zwaarwegende belangen of omdat niemand het nodig vindt. -/
  ontheven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 258a, sinds 1 juli 2025: moet de verdachte in persoon komen? Bij het hof geldt hetzelfde (art. 412 lid 1). -/
@[artikel "258a" 1, artikel "258a" 2, artikel "412" 1]
def Verschijningsplicht.geldt (p : Verschijningsplicht) : Bool := p.detentie.vast && p.inhoudelijk && p.misdrijf && !p.ontheven

/-- Art. 258a lid 1 onder a en b: valt dit feit eronder? -/
@[artikel "258a" 1]
def art258a_misdrijf (f : Feit) (artikel : Artikelnr) (lid onderdeel : Nat) (art6WVW : Bool := false) : Bool :=
  art51e_misdrijf f (some (artikel, lid)) art6WVW || (f.soort == .misdrijf && art258a_onderB artikel lid onderdeel)

/-- **Waar het slachtoffer mag spreken, moet een gedetineerde verdachte luisteren.** Bij elk misdrijf met spreekrecht is hij verplicht te komen, tenzij de
voorzitter hem ontheft. -/
theorem art258a_bijSpreekrecht (f : Feit) (a : Artikelnr) (lid o : Nat) (w : Bool) (h : art51e_misdrijf f (some (a, lid)) w = true)
    (d : Detentie) (v : d.vast = true) : ({ detentie := d, misdrijf := art258a_misdrijf f a lid o w } : Verschijningsplicht).geldt = true := by
  simp [Verschijningsplicht.geldt, art258a_misdrijf, h, v]

/-- **Wie op vrije voeten is, hoeft nooit te komen**, hoe zwaar het misdrijf ook is, ook niet als zijn voorlopige hechtenis is geschorst. -/
theorem art258a_vrijeVoeten (p : Verschijningsplicht) (h : p.detentie = .geen ∨ p.detentie = .voorlopigeHechtenis true) : p.geldt = false := by
  rcases h with h | h <;> simp [Verschijningsplicht.geldt, h, Detentie.vast]

/-! ## Termijnen (art. 262, 263 en 265) -/

/-- Art. 262 lid 1: de laatste dag voor een bezwaarschrift. -/
@[artikel "262" 1]
def art262_bezwaarTot (betekend : Dag) : Dag := uitersteDag betekend 8

/-- Art. 262 lid 2: mag het onderzoek beginnen? Zolang de termijn loopt, alleen met toestemming, die ook het bezwaar prijsgeeft. -/
@[artikel "262" 2]
def art262_magBeginnen (betekend zitting : Dag) (toestemming : Bool) : Bool := toestemming || decide (art262_bezwaarTot betekend < zitting)

/-- Wat de rechtbank op het bezwaarschrift beslist (art. 262 lid 4–6). -/
@[artikel "262" 4, artikel "262" 5, artikel "262" 6]
inductive Bezwaaruitkomst where
  | onbevoegd
  | buitenVervolging
  | verdachteNietOntvankelijk
  | ongegrond
  deriving DecidableEq, Repr

/-- De invoer voor de beslissing op het bezwaarschrift. -/
structure Bezwaarschrift262 where
  tijdigEnZonderAfstand : Bool := true
  rechtbankBevoegd : Bool := true
  officierOntvankelijk : Bool := true
  feitStrafbaar : Bool := true
  verdachteStrafbaar : Bool := true
  voldoendeAanwijzing : Bool := true
  deriving DecidableEq, Repr

/-- Art. 262 lid 4–6, in de volgorde van de wet; de niet-ontvankelijkheid van de verdachte gaat hier voor, omdat dan geen bezwaar voorligt. -/
@[artikel "262" 3, artikel "262" 4, artikel "262" 5, artikel "262" 6]
def Bezwaarschrift262.uitkomst (b : Bezwaarschrift262) : Bezwaaruitkomst :=
  if !b.tijdigEnZonderAfstand then .verdachteNietOntvankelijk
  else if !b.rechtbankBevoegd then .onbevoegd
  else if !b.officierOntvankelijk || !b.feitStrafbaar || !b.verdachteStrafbaar || !b.voldoendeAanwijzing then .buitenVervolging
  else .ongegrond

/-- Art. 262 lid 7: vervalt de dagvaarding? Bij een deel wordt de tenlastelegging aangepast. -/
@[artikel "262" 7]
def Bezwaaruitkomst.dagvaardingVervalt (u : Bezwaaruitkomst) (geheel onherroepelijk : Bool) : Bool :=
  (u == .onbevoegd || u == .buitenVervolging) && geheel && onherroepelijk

/-- Art. 262a: wie kan verder na de beslissing van de rechtbank (`hof := false`) of het hof? Steeds binnen veertien dagen; het hof en de Hoge Raad
beslissen zo spoedig mogelijk (lid 3). -/
@[artikel "262a" 1, artikel "262a" 2, artikel "262a" 3]
def art262a_beroep (u : Bezwaaruitkomst) (hof doorVerdachte : Bool) : Bool :=
  if doorVerdachte then hof else u == .onbevoegd || u == .buitenVervolging

/-- **De verdachte kan een ongegrond bezwaarschrift niet aan het hof voorleggen**, de officier een gegrond wel. -/
theorem art262a_eenzijdig : art262a_beroep .ongegrond false true = false ∧ art262a_beroep .buitenVervolging false false = true := by decide

/-- Art. 265 lid 1: het minimum aantal dagen tussen betekening en zitting: tien, of vier bij bevelen tot handhaving van de openbare orde. -/
@[artikel "265" 1]
def art265_termijn (openbareOrde : Bool) : Nat := if openbareOrde then 4 else 10

/-- Art. 265 lid 1 en 2: is de termijn in acht genomen? De dagen moeten *tussen* betekening en zitting liggen. Verkorten kan met een getekende
verklaring bij de uitreiking in persoon. -/
@[artikel "265" 1, artikel "265" 2]
def art265_opTijd (betekend zitting : Dag) (openbareOrde verkortingGetekend : Bool) : Bool :=
  verkortingGetekend || decide (betekend + art265_termijn openbareOrde < zitting)

/-- **Wie op tien dagen is gedagvaard, had nog volledig bezwaar kunnen maken**: de acht dagen van art. 262 passen in de gewone termijn van art. 265,
zolang de laatste dag niet door een weekeinde of feestdag opschuift. -/
theorem art265_bezwaarPast (b z : Dag) (h : art265_opTijd b z false false = true) (geenUitloop : art262_bezwaarTot b = b + 8) :
    art262_magBeginnen b z false = true := by
  have h' : b + (10 : Nat) < z := by simpa [art265_opTijd, art265_termijn] using h
  simp only [art262_magBeginnen, geenUitloop, Bool.false_or, decide_eq_true_eq]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) b) h'

/-- **Bij bevelen tot handhaving van de openbare orde past het bezwaar niet**: na vier dagen kan de zitting niet beginnen zonder toestemming, want de
acht dagen lopen nog. -/
theorem art265_ordeBezwaarPastNiet : art265_opTijd (Datum.nr ⟨2024, 2, 5⟩) (Datum.nr ⟨2024, 2, 12⟩) true false = true ∧
    art262_magBeginnen (Datum.nr ⟨2024, 2, 5⟩) (Datum.nr ⟨2024, 2, 12⟩) false = false := by
  set_option maxRecDepth 8000 in decide

/-- Wat er gebeurt als de termijn niet is gehaald (art. 265 lid 3). `nietGeschaad`: de rechtbank vindt gemotiveerd dat hij niet wordt geschaad. -/
@[artikel "265" 3]
def art265_schorsen (opTijd verschenen uitstelGevraagd nietGeschaad : Bool) : Bool :=
  !opTijd && (!verschenen || (uitstelGevraagd && !nietGeschaad))

/-- Art. 263 lid 2: de laatste dag waarop de verdachte getuigen en deskundigen kan opgeven. Bij ten minste veertien dagen: tien dagen voor de zitting;
anders de vierde dag na de betekening, maar uiterlijk de derde dag voor de zitting. -/
@[artikel "263" 2]
def art263_opgaveTot (betekend zitting : Dag) : Dag :=
  if betekend + 14 < zitting then zitting - 10 else min (betekend + 4) (zitting - 3)

/-- **Wie op de kortste gewone termijn wordt gedagvaard, heeft vier dagen om getuigen op te geven.** -/
theorem art263_vierDagen (b : Nat) : art263_opgaveTot b (b + 11) = b + 4 := by
  have h1 : ¬ ((b + 14 : Nat) < (b + 11 : Nat)) := by omega
  have h2 : (b + 4 : Nat) ≤ b + 11 - 3 := by omega
  exact (ite_eq_right h1).trans (Nat.min_eq_left h2)

/-- Art. 263 lid 1 en 3–5: ook een tolk kan hij vragen; opgave kan in persoon of schriftelijk, en geldt op de dag van ontvangst. De officier roept op,
ook op bevel van de voorzitter. -/
@[artikel "263" 1, artikel "263" 3, artikel "263" 4, artikel "263" 5]
def art263_opgaveTijdig (ontvangen betekend zitting : Dag) : Bool := decide (ontvangen ≤ art263_opgaveTot betekend zitting)

/-! ## Weigering door de officier (art. 264) -/

/-- De gronden om een opgegeven getuige of deskundige niet op te roepen. -/
@[artikel "264" 1, artikel "264" 2]
inductive Weigergrond where
  /-- Lid 1 a: komt niet binnen aanvaardbare tijd. -/
  | onaannemelijk
  /-- Lid 1 b. -/
  | gezondheid
  /-- Lid 1 c. -/
  | geenSchadeVerdediging
  /-- Lid 2 a: hij ís bedreigde of afgeschermde getuige. -/
  | anoniemeStatus
  /-- Lid 2 b: anonimiteit is toegezegd. -/
  | anonimiteitToegezegd
  deriving DecidableEq, Repr

/-- Kan de officier op deze grond ook een bevel van de rechtbank weigeren uit te voeren? Steeds gemotiveerd en onverwijld gemeld (lid 3). -/
@[artikel "264" 1, artikel "264" 2, artikel "264" 3]
def Weigergrond.tegenRechtbank : Weigergrond → Bool
  | .anoniemeStatus | .anonimiteitToegezegd => true
  | _ => false

/-! ## Intrekken (art. 266 en 267) -/

/-- Art. 266 lid 1: intrekken tot het onderzoek op de zitting begint, schriftelijk gemeld aan verdachte en benadeelde partij. -/
@[artikel "266" 1, artikel "266" 2]
def art266_intrekken (onderzoekBegonnen : Bool) : Bool := !onderzoekBegonnen

/-- Art. 266 lid 3 en 267: na intrekking zonder kennisgeving van niet verdere vervolging kan de verdachte een termijn laten stellen, die de rechtbank
telkens kan verlengen. -/
@[artikel "266" 3, artikel "267" 1, artikel "267" 2]
def art267_termijnVragen (ingetrokken kennisgevingBetekend : Bool) : Bool := ingetrokken && !kennisgevingBetekend

end Wetgeving.WetboekVanStrafvordering
