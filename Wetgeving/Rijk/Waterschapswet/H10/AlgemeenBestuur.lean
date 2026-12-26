import Wetgeving.Rijk.Gemeentewet.H09.Voorstel
import Wetgeving.Rijk.Waterschapswet.H09.AlgemeneBepalingen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafmaat

/-!
# Waterschapswet, hoofdstuk X: de bevoegdheid van het algemeen bestuur (art. 77–83)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Art. 82 is vervallen.
-/

namespace Wetgeving.Waterschapswet

open WetboekVanStrafrecht (Strafbedreiging BijkomendeStraf Feitsoort)

/-! ## Art. 77 en 78: wie besluit -/

/-- Art. 77: de bevoegdheid tot regeling en bestuur berust bij het algemeen bestuur, tenzij zij door reglement, wet of AMvB aan het dagelijks bestuur of de voorzitter is toegekend. -/
@[artikel "77"]
def art77_bevoegd (toegekendAan : Option Orgaan) : Orgaan := toegekendAan.getD .algemeenBestuur

/-- Art. 78 lid 1: mag het algemeen bestuur deze verordening maken? Als het haar nodig oordeelt voor een taak waarvoor het waterschap bevoegd is (art. 56), en zij niet strijdt met hogere regels (art. 59). -/
@[artikel "78" 1]
def art78_magVerordenen (nodigGeoordeeld : Bool) (bron : Bevoegdheidsbron) (inStrijdMetHogereRegeling : Bool) : Bool := nodigGeoordeeld && bron.bevoegd && art59_lid1_toegestaan true inStrijdMetHogereRegeling

/-- Art. 78 lid 2: wie de legger met onderhoudsplichtigen of onderhoudsverplichtingen vaststelt. -/
@[artikel "78" 2]
def art78_lid2_legger : Orgaan := .algemeenBestuur

/-- **De keur en de legger komen van het algemeen bestuur**, en een keur over iets anders dan de eigen taken is onbevoegd. -/
theorem art78_grenzen (n r s : Bool) (o : Orgaan) (t : Taak) : art78_magVerordenen n (.taak t r) s = (n && r && !s) ∧ art78_magVerordenen n .anderBelang s = false ∧ art77_bevoegd none = art78_lid2_legger ∧ art77_bevoegd (some o) = o := by
  cases n <;> cases r <;> cases s <;> simp [art78_magVerordenen, Bevoegdheidsbron.bevoegd, art59_lid1_toegestaan, art77_bevoegd, art78_lid2_legger]

/-! ## Art. 79 en 80: participatie en de keur -/

/-- Art. 79 lid 1 en 3: heeft het algemeen bestuur gedaan wat moet? Er is een verordening, met voorwaarden waaronder ingezetenen en maatschappelijke partijen taken kunnen uitvoeren. -/
@[artikel "79" 1, artikel "79" 3]
def art79_volledig (p : Gemeentewet.Participatieregeling) : Bool := p.vastgesteld && p.voorwaardenTaken

/-- Art. 79 lid 2: kiest het voor inspraak zonder iets anders te bepalen, dan geldt afdeling 3.4 Awb. -/
@[artikel "79" 2]
def art79_afdeling3_4 (p : Gemeentewet.Participatieregeling) : Bool := p.vastgesteld && p.inspraak && !p.andereProcedure

/-- Art. 79 lid 3: kan een ander deze taak van het waterschap uitvoeren? Als deze of de andere wet zich niet verzet. -/
@[artikel "79" 3]
def art79_lid3_overneembaar (strijdMetWet : Bool) : Bool := !strijdMetWet

/-- **Bewoners kunnen vragen zelf het onderhoud van een sloot te doen**; anders dan bij de gemeente hoeft het algemeen bestuur de uitvoering daarvoor niet eerst op te dragen. -/
theorem art79_elkeEis (v i a t s : Bool) : art79_volledig ⟨v, i, a, t⟩ = (v && t) ∧ art79_afdeling3_4 ⟨v, i, a, t⟩ = (v && i && !a) ∧ art79_lid3_overneembaar s = !s := ⟨rfl, rfl, rfl⟩

/-- De voorbereiding en toezending van een keur (art. 80). -/
@[artikel "80" 1, artikel "80" 2]
structure Keurprocedure where
  /-- Lid 1: tegelijk met de terinzagelegging ging het ontwerp naar elke gemeente in het gebied. -/
  naarGemeenten : Bool
  vaststelling : Dag
  /-- Lid 2: de dag van toezending aan gedeputeerde staten. -/
  naarGS : Dag
  /-- Lid 2: met de bedenkingen en het standpunt daarover. -/
  metBedenkingenEnStandpunt : Bool
  deriving DecidableEq, Repr

/-- Art. 80: is de procedure gevolgd? Het besluit gaat binnen vier weken naar gedeputeerde staten; goedkeuring is niet nodig. -/
@[artikel "80" 1, artikel "80" 2]
def Keurprocedure.inOrde (k : Keurprocedure) : Bool := k.naarGemeenten && k.metBedenkingenEnStandpunt && decide (k.vaststelling ≤ k.naarGS) && (AlgemeneTermijnenwet.einddag k.vaststelling (.weken 4)).any (k.naarGS ≤ ·)

/-- Elke eis telt; vier weken na maandag 7 september 2026 is maandag 5 oktober. -/
theorem keurprocedure_elkeEis (g b : Bool) : let d := Datum.nr ⟨2026, 9, 7⟩
    (Keurprocedure.mk g d (d + 28) b).inOrde = (g && b) ∧ (Keurprocedure.mk true d (d + 29) true).inOrde = false ∧ (Keurprocedure.mk true d (d - 1) true).inOrde = false := by cases g <;> cases b <;> decide +kernel

/-! ## Art. 81: straf op overtreding van een keur -/

/-- Art. 81 lid 1: het hoogste wat een keur kan stellen: hechtenis van drie maanden of geldboete van de tweede categorie. -/
@[artikel "81" 1]
def art81_maximum : Strafbedreiging where
  hechtenis := some (.maanden 3)
  geldboete := .categorie .tweede

/-- Art. 81 lid 1: blijft de strafbedreiging daarbinnen? Bijkomend is alleen openbaarmaking van de uitspraak toegestaan. -/
@[artikel "81" 1]
def art81_toegestaan (s : Strafbedreiging) (bijkomend : List BijkomendeStraf := []) : Bool :=
  s.gevangenisstraf.isNone && bijkomend.all (· == .openbaarmakingUitspraak) && s.hechtenis.all (fun d => decide (d.inDagen ≤ WetboekVanStrafrecht.maand 3)) &&
    match s.geldboete with
    | .geen => true
    | .categorie c => decide (c.nummer ≤ 2)
    | .bedrag euro => decide (euro ≤ WetboekVanStrafrecht.art23_lid4_bedrag .tweede)

/-- Art. 81 lid 2: de feiten zijn overtredingen. -/
@[artikel "81" 2]
def art81_lid2_feitsoort : Feitsoort := .overtreding

/-- Een vroegere veroordeling (art. 81 lid 3). -/
@[artikel "81" 3]
structure Veroordeling where
  onherroepelijk : Dag
  /-- Wegens gelijke overtreding; bij een veroordeling in een andere EU-lidstaat: wegens soortgelijke feiten. -/
  gelijk : Bool
  /-- In Nederland of een andere lidstaat van de Europese Unie. -/
  inEU : Bool
  deriving DecidableEq, Repr

/-- Art. 81 lid 3: telt zij als recidive voor een feit op deze dag? Zolang er nog geen jaar is verlopen sinds zij onherroepelijk werd. -/
@[artikel "81" 3]
def Veroordeling.recidive (v : Veroordeling) (feit : Dag) : Bool := v.gelijk && v.inEU && decide (v.onherroepelijk ≤ feit) && decide (feit < Kalender.jarenLater v.onherroepelijk 1)

/-- Art. 81 lid 3: de hoogste hechtenis in dagen: het dubbele bij recidive. De boete gaat niet omhoog. -/
@[artikel "81" 1, artikel "81" 3]
def art81_hechtenis (gesteld : Strafbedreiging) (eerder : List Veroordeling) (feit : Dag) : Option Nat :=
  gesteld.hechtenis.map fun h => if eerder.any (·.recidive feit) then 2 * h.inDagen else h.inDagen

/-- Het maximum zelf mag; een maand meer, een hogere categorie of verbeurdverklaring niet, en gevangenisstraf nooit. -/
theorem art81_grenzen : (∀ g, art81_toegestaan { gevangenisstraf := some g } = false) ∧ art81_toegestaan art81_maximum = true ∧ art81_toegestaan art81_maximum [.openbaarmakingUitspraak] = true ∧ art81_toegestaan { hechtenis := some (.maanden 4) } = false ∧
    art81_toegestaan { geldboete := .categorie .derde } = false ∧ art81_toegestaan {} [.verbeurdverklaring] = false ∧ art81_lid2_feitsoort = .overtreding := by refine ⟨fun g => rfl, by decide⟩

/-- **Wie binnen een jaar weer dezelfde keur overtreedt, kan zes maanden hechtenis krijgen in plaats van drie**, ook na een Belgische veroordeling. De Gemeentewet kent deze verdubbeling niet. -/
theorem art81_recidive (g e : Bool) : let d := Datum.nr ⟨2026, 3, 1⟩
    art81_hechtenis art81_maximum [⟨d, g, e⟩] (d + 364) = some (if g && e then 2 * WetboekVanStrafrecht.maand 3 else WetboekVanStrafrecht.maand 3) ∧ art81_hechtenis art81_maximum [⟨d, true, true⟩] (d + 365) = some (WetboekVanStrafrecht.maand 3) ∧
    art81_hechtenis art81_maximum [⟨d, true, true⟩] (d - 1) = some (WetboekVanStrafrecht.maand 3) ∧ art81_hechtenis {} [⟨d, true, true⟩] d = none := by cases g <;> cases e <;> decide +kernel

/-! ## Art. 83: overdracht aan het dagelijks bestuur -/

/-- Een bevoegdheid van het algemeen bestuur, voor zover art. 83 er iets over zegt. -/
@[artikel "83" 1, artikel "83" 2, artikel "83" 3]
inductive BevoegdheidAB where
  | begroting | jaarrekening
  /-- c: regels over beleid, beheer en controle (art. 108 en 109). -/
  | financieleRegels
  /-- d: belastingen of rechten heffen. -/
  | heffen
  /-- e: verordeningen vaststellen. -/
  | verordening
  /-- Lid 3: nadere regels bij een keur; `aangewezen`: over een onderwerp dat het algemeen bestuur in zijn verordening aanwees. -/
  | nadereRegelsBijKeur (aangewezen : Bool)
  /-- f. -/
  | peilbesluit
  /-- g: een plan krachtens een bijzondere wet. -/
  | planBijzondereWet
  /-- Art. 51aa: het instellen en benoemen van de rekenkamer; lid 2 noemt dat niet. -/
  | rekenkamer
  | overig
  deriving DecidableEq, Repr

/-- Art. 83 lid 1–3: kan zij aan het dagelijks bestuur worden overgedragen? -/
@[artikel "83" 1, artikel "83" 2, artikel "83" 3]
def BevoegdheidAB.overdraagbaar (b : BevoegdheidAB) (aardVerzetZich : Bool) : Bool :=
  !aardVerzetZich && match b with
    | .begroting | .jaarrekening | .financieleRegels | .heffen | .verordening | .peilbesluit | .planBijzondereWet => false
    | .nadereRegelsBijKeur aangewezen => aangewezen
    | .rekenkamer | .overig => true

/-- **Hoe hoog het water in de sloot staat, kan alleen het algemeen bestuur beslissen**: een peilbesluit is niet over te dragen, evenmin als belasting, ook geen leges. **Het instellen van de rekenkamer staat niet in de lijst**, net als in de Provinciewet. -/
theorem overdraagbaar_lijst (a : Bool) : ([.begroting, .jaarrekening, .financieleRegels, .heffen, .verordening, .peilbesluit, .planBijzondereWet] : List BevoegdheidAB).all (!·.overdraagbaar false) = true ∧ (BevoegdheidAB.nadereRegelsBijKeur a).overdraagbaar false = a ∧
    BevoegdheidAB.rekenkamer.overdraagbaar a = !a ∧ BevoegdheidAB.overig.overdraagbaar a = !a := by cases a <;> decide

/-- Art. 83 lid 4: de voorschriften over de bevoegdheid, haar uitoefening en het toezicht gaan mee met een overgedragen bevoegdheid, die over vergaderingen niet. -/
@[artikel "83" 4]
def art83_lid4_gaatMee : Gemeentewet.Voorschriftsoort → Bool
  | .bevoegdheid | .uitoefening | .toezicht => true
  | .vergaderingen => false

/-- **Wat het algemeen bestuur overdraagt, verdwijnt achter gesloten deuren**: het dagelijks bestuur hoeft er niet in het openbaar over te vergaderen. -/
theorem art83_lid4_vergaderingen (v : Gemeentewet.Voorschriftsoort) : (art83_lid4_gaatMee v = false ↔ v = .vergaderingen) ∧ art83_lid4_gaatMee v = v.gaatMee := by cases v <;> decide

end Wetgeving.Waterschapswet
