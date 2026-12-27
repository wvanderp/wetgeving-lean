import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Begrippen
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Samenstelling

/-!
# Comptabiliteitswet 2016, hoofdstuk 5: publiek geld buiten het Rijk (art. 5.1–5.8 en 6.7)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- De uitzonderingen van art. 5.2 lid 2. -/
@[artikel "5.2" 2]
inductive Bankuitzondering where
  /-- a: de wettelijke taak is overwegend een private taak. -/
  | privateTaak
  /-- b: geld aantrekken om het bij derden uit te zetten is de taak zelf. -/
  | bankieren
  /-- c: de taak is klein naast de andere taken. -/
  | geringeTaak
  /-- d: weinig geld in kas of weinig ontvangsten. -/
  | onderDrempel
  /-- e: de minister van Financiën zonderde haar uit. -/
  | uitgezonderd
  deriving DecidableEq, Repr

/-- Een rechtspersoon met publiek geld. -/
@[artikel "5.2" 1, artikel "5.2" 3, artikel "5.4" 1]
structure Geldbeheerder where
  organisatie : Organisatie
  uitzonderingen : List Bankuitzondering := []
  /-- Art. 5.2 lid 3: een publieke taak die risicoarm beheer verlangt, vindt Financiën. -/
  publiekeTaakRisicoarm : Bool := false
  /-- Art. 5.4 lid 1: zij beheert publieke liquide middelen. -/
  publiekeMiddelen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5.2 lid 1–3: moet zij haar geld bij de schatkist aanhouden? -/
@[artikel "5.2" 1, artikel "5.2" 2, artikel "5.2" 3]
def Geldbeheerder.verplicht (g : Geldbeheerder) : Bool := (g.organisatie.metWettelijkeTaak && g.uitzonderingen.isEmpty) || g.publiekeTaakRisicoarm

/-- Art. 5.4 lid 1: mag zij het vrijwillig? Op verzoek, en als Financiën risicoarm beheer wenselijk vindt. -/
@[artikel "5.4" 1]
def Geldbeheerder.vrijwilligMogelijk (g : Geldbeheerder) (verzoek wenselijk : Bool) : Bool :=
  verzoek && wenselijk && (g.publiekeMiddelen || (g.organisatie.metWettelijkeTaak && g.uitzonderingen.any fun u => u == .geringeTaak || u == .onderDrempel || u == .uitgezonderd))

/-- Art. 5.7 lid 1 en 3: moet zij haar geld uitzetten in producten die aan de eisen van Financiën voldoen? Alleen bij uitzondering d of e, en als de vakminister geen eigen regels stelde. -/
@[artikel "5.7" 1, artikel "5.7" 3]
def Geldbeheerder.prudentUitzetten (g : Geldbeheerder) (eigenRegelsVakminister : Bool) : Bool :=
  g.organisatie.metWettelijkeTaak && !eigenRegelsVakminister && g.uitzonderingen.any fun u => u == .onderDrempel || u == .uitgezonderd

/-- Art. 5.2 lid 4, 5.4 lid 2, 5.7 lid 2 en 5.8 lid 2: vallen deze middelen onder het hoofdstuk? Eigen, privaat geld niet, als het apart in de jaarrekening staat. -/
@[artikel "5.2" 4, artikel "5.4" 2, artikel "5.7" 2, artikel "5.8" 2]
def middelenVallenEronder (privaat adequaatSeparaatVerantwoord : Bool) : Bool := !(privaat && adequaatSeparaatVerantwoord)

/-- Art. 5.2 lid 5: kan Financiën bepaalde publieke middelen op verzoek vrijstellen? -/
@[artikel "5.2" 5]
def deelvrijstellingMogelijk (verzoek noodzaakAannemelijk geenAfbreuk : Bool) : Bool := verzoek && noodzaakAannemelijk && geenAfbreuk

/-- **Een instelling met een kleine kas mag haar geld elders zetten, maar niet waar zij wil.** Is haar taak vooral privaat of zelf een bank, dan laat dit hoofdstuk haar vrij; is de publieke taak maar klein, dan ook. -/
theorem uitzondering_nietVrij (u : Bankuitzondering) (v w : Bool) : let zbo : Geldbeheerder := ⟨⟨.rechtspersoon, true, true⟩, [u], false, false⟩
    zbo.verplicht = false ∧ (zbo.prudentUitzetten false = true ↔ u = .onderDrempel ∨ u = .uitgezonderd) ∧ zbo.prudentUitzetten true = false ∧ (zbo.vrijwilligMogelijk true true = true ↔ u ≠ .privateTaak ∧ u ≠ .bankieren) ∧ (zbo.vrijwilligMogelijk v w = true → v = true ∧ w = true) := by
  cases u <;> cases v <;> cases w <;> decide

/-- **Hoofdstuk 5 dwingt een gemeente niet als "rechtspersoon met een wettelijke taak".** Alleen via lid 3, een oordeel van Financiën over haar publieke taak, zou het naar de letter kunnen. -/
theorem gemeente_nietVerplicht (t h r p : Bool) (l : List Bankuitzondering) (e : Bool) : (Geldbeheerder.mk ⟨.gemeente, t, h⟩ l r p).verplicht = r ∧ (Geldbeheerder.mk ⟨.gemeente, t, h⟩ l r p).prudentUitzetten e = false := by
  simp [Geldbeheerder.verplicht, Geldbeheerder.prudentUitzetten, Organisatie.metWettelijkeTaak, Organisatiesoort.andereOverheid]

/-- Eigen geld blijft alleen buiten schot als het in de boeken herkenbaar is. -/
theorem privaatGeld_apart (p a x y z : Bool) : (middelenVallenEronder p a = false ↔ p = true ∧ a = true) ∧ (deelvrijstellingMogelijk x y z = true ↔ x = true ∧ y = true ∧ z = true) := by cases p <;> cases a <;> cases x <;> cases y <;> cases z <;> decide

/-! ## Aanwijzing en subsidievoorschotten (art. 5.1 en 5.3) -/

/-- Een aanwijzing als bankierende of uitzettende rechtspersoon (art. 5.1). -/
@[artikel "5.1" 1, artikel "5.1" 2]
structure Bankaanwijzing where
  doorFinancien : Bool
  vakministerAkkoord : Bool
  openbaarGemaakt : Bool
  deriving DecidableEq, Repr

/-- Art. 5.1 lid 1 en 2. -/
@[artikel "5.1" 1, artikel "5.1" 2]
def Bankaanwijzing.inOrde (b : Bankaanwijzing) : Bool := b.doorFinancien && b.vakministerAkkoord && b.openbaarGemaakt

/-- Art. 5.1 lid 2: de aanwijzing met de ogen van art. 1:3 Awb: een publiekrechtelijke rechtshandeling van een bestuursorgaan, gericht op één rechtspersoon. `schriftelijk`: zij staat op papier; dat volgt uit de plicht haar openbaar te maken. -/
@[artikel "5.1" 2]
def Bankaanwijzing.alsBesluit (b : Bankaanwijzing) (schriftelijk : Bool) : Awb.Besluitfeiten :=
  { doorBestuursorgaan := b.doorFinancien = true, schriftelijk := schriftelijk = true, publiekrechtelijkeRechtshandeling := True, algemeneStrekking := False }

/-- **Tegen de aanwijzing staan bezwaar en beroep open.** Dat zij een besluit is, zegt art. 5.1 lid 2 met zoveel woorden, en het volgt ook al uit de Awb: het is zelfs een beschikking. -/
theorem aanwijzing_isBeschikking (b : Bankaanwijzing) (h : b.inOrde = true) : Awb.art1_3_besluit (b.alsBesluit true) ∧ Awb.art1_3_beschikking (b.alsBesluit true) ∧ ¬ Awb.art1_3_besluit (b.alsBesluit false) := by
  simp only [Bankaanwijzing.inOrde, Bool.and_eq_true] at h
  exact ⟨⟨h.1.1, rfl, trivial⟩, ⟨⟨h.1.1, rfl, trivial⟩, id⟩, fun hb => by simpa [Bankaanwijzing.alsBesluit] using hb.2.1⟩

/-- Art. 5.3: kan een subsidieontvanger verplicht worden voorschotten bij de schatkist aan te houden? -/
@[artikel "5.3"]
def voorschotVerplichtMogelijk (tenLasteVanRijksbegroting voorschotten natuurlijkPersoon financienAkkoord : Bool) : Bool := tenLasteVanRijksbegroting && voorschotten && !natuurlijkPersoon && financienAkkoord

/-- **Geen minister kan het alleen.** Financiën heeft de vakminister nodig om een instelling aan te wijzen, de vakminister heeft Financiën nodig bij een subsidievoorschot. Een burger met subsidie hoeft nooit naar de schatkist. -/
theorem bank_samen (a b c r v f : Bool) : ((Bankaanwijzing.mk a b c).inOrde = true ↔ a = true ∧ b = true ∧ c = true) ∧ voorschotVerplichtMogelijk r v true f = false ∧ voorschotVerplichtMogelijk true true false true = true ∧ voorschotVerplichtMogelijk r v false false = false ∧
    voorschotVerplichtMogelijk false v false f = false ∧ voorschotVerplichtMogelijk r false false f = false := by
  cases a <;> cases b <;> cases c <;> cases r <;> cases v <;> cases f <;> decide

/-! ## Lenen bij de schatkist (art. 5.5 en 5.6) -/

/-- Krediet van de schatkist (art. 5.5 lid 1–3). -/
@[artikel "5.5" 1, artikel "5.5" 2, artikel "5.5" 3]
inductive Krediet where
  /-- Lid 2: een lening; `vasteActivaVoorTaak`: voor investeringen in vaste activa die de publieke taak nodig heeft. -/
  | lening (vasteActivaVoorTaak : Bool)
  /-- Lid 3: rood staan; `tijdelijkTekort`. -/
  | rekeningCourant (tijdelijkTekort : Bool)
  deriving DecidableEq, Repr

/-- Art. 5.5 lid 1–3 en 5.6: kan Financiën het verstrekken? Alleen aan wie bij de schatkist bankiert, verplicht of vrijwillig, en met de vakminister. -/
@[artikel "5.5" 1, artikel "5.5" 2, artikel "5.5" 3, artikel "5.6" 1, artikel "5.6" 2]
def Krediet.mogelijk (bankiert vakministerAkkoord : Bool) : Krediet → Bool
  | .lening b | .rekeningCourant b => bankiert && vakministerAkkoord && b

/-- Art. 5.5 lid 4 en 5: ten laste van welke minister de schuld komt als de instelling niet betaalt. `andere`: een andere minister, en of die instemt. Lid 4 zegt "kan": boekt Financiën niet over, dan blijft het verlies bij de Nationale Schuld. -/
@[artikel "5.5" 4, artikel "5.5" 5, artikel "5.6" 2]
def wanbetalingTenLasteVan (boektOver : Bool) (andere : Option (Minister × Bool)) : Minister :=
  if !boektOver then Begroting.nationaleSchuld.beheerder .vakminister else match andere with
    | some (m, true) => m
    | _ => Begroting.departementaal.beheerder .vakminister

/-- **Betaalt een instelling haar lening niet terug, dan kan de vakminister ervoor opdraaien**, en een andere minister alleen als die ja zegt. Voor salarissen of een blijvend gat leent de schatkist niet. -/
theorem krediet_vakminister (b v : Bool) (m : Minister) : wanbetalingTenLasteVan true none = .vakminister ∧ wanbetalingTenLasteVan true (some (m, false)) = .vakminister ∧ wanbetalingTenLasteVan true (some (m, true)) = m ∧ wanbetalingTenLasteVan false none = .financien ∧
    (Krediet.lening false).mogelijk b v = false ∧ (Krediet.rekeningCourant false).mogelijk b v = false ∧ (Krediet.lening true).mogelijk b v = (b && v) ∧ (Krediet.rekeningCourant true).mogelijk b v = (b && v) := by
  cases b <;> cases v <;> cases m <;> decide

/-! ## Speculeren en toezicht (art. 5.8 en 6.7) -/

/-- Art. 5.8 lid 1 en 2: is dit verboden? Geld aantrekken met als doel aan het uitzetten te verdienen. `onderHoofdstuk`: de rechtspersoon valt onder art. 5.2 lid 1 of 3, 5.4 of 5.7. -/
@[artikel "5.8" 1, artikel "5.8" 2]
def bankierenVerboden (onderHoofdstuk doelWinstUitUitzetten privaat separaat : Bool) : Bool := onderHoofdstuk && doelWinstUitUitzetten && middelenVallenEronder privaat separaat

/-- Wat de vakminister kan doen bij een aangewezen rechtspersoon (art. 6.7 lid 2–4). -/
@[artikel "6.7" 2, artikel "6.7" 3, artikel "6.7" 4]
inductive Banktoezicht where
  /-- Lid 2. -/
  | informatieVragen
  /-- Lid 3: onderzoek door de eigen accountant van de rechtspersoon. -/
  | onderzoekLatenDoen (doorEigenAccountant : Bool)
  /-- Lid 4: de aanwijzing zich aan de regels te houden; `overtreding`. -/
  | aanwijzing (overtreding : Bool)
  /-- Een boete of dwangsom staat er niet. -/
  | boete
  deriving DecidableEq, Repr

/-- Art. 6.7 lid 1–4: kan dit? Alleen bij wie krachtens art. 5.1 lid 1 is aangewezen. -/
@[artikel "6.7" 1, artikel "6.7" 2, artikel "6.7" 3, artikel "6.7" 4]
def Banktoezicht.mogelijk (aangewezen : Bool) : Banktoezicht → Bool
  | .informatieVragen => aangewezen
  | .onderzoekLatenDoen b | .aanwijzing b => aangewezen && b
  | .boete => false

/-- **Speculeren met publiek geld is verboden, maar op dat verbod staat in deze wet geen straf.** De minister kan een aanwijzing geven, en alleen aan wie is aangewezen. -/
theorem speculeren_geenStraf (a p s : Bool) (t : Banktoezicht) : bankierenVerboden true true false s = true ∧ bankierenVerboden true true true true = false ∧ bankierenVerboden true false p s = false ∧ bankierenVerboden false true p s = false ∧ Banktoezicht.boete.mogelijk a = false ∧ t.mogelijk false = false ∧
    (Banktoezicht.aanwijzing true).mogelijk true = true ∧ (Banktoezicht.aanwijzing false).mogelijk a = false ∧ (Banktoezicht.onderzoekLatenDoen false).mogelijk a = false ∧ (Banktoezicht.onderzoekLatenDoen true).mogelijk true = true ∧ Banktoezicht.informatieVragen.mogelijk true = true := by
  cases a <;> cases p <;> cases s <;> (rcases t with _ | b | b | _) <;> first | decide | (cases b <;> decide)

end Wetgeving.Comptabiliteitswet2016
