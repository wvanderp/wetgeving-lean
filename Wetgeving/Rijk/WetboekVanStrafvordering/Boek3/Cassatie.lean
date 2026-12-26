import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.HogerBeroep
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.Beschikkingen

/-!
# Wetboek van Strafvordering, Boek 3, titel III en VII: cassatie (art. 427–444 en 456)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- **Art. 427 lid 1–3: staat cassatie open tegen dit arrest?** Bij overtredingen niet zonder straf of met hoogstens € 250 boete, behalve bij een
verordening. -/
@[artikel "427" 1, artikel "427" 2, artikel "427" 3]
def Rechtsmiddelzaak.cassatie (z : Rechtsmiddelzaak) : Bool := z.soort == .misdrijf || !z.gering 250 || z.verordening

/-- Tussen € 51 en € 250 is het hof de laatste rechter voor een overtreding uit de wet. -/
theorem art427_hofLaatste (b : Nat) (h : 50 < b) (k : b ≤ 250) : ({ soort := .overtreding, alleenBoete := some b } : Rechtsmiddelzaak).hogerBeroep true = true ∧
    ({ soort := .overtreding, alleenBoete := some b } : Rechtsmiddelzaak).cassatie = false := by
  have : ¬ b ≤ 50 := by omega
  simp [Rechtsmiddelzaak.hogerBeroep, Rechtsmiddelzaak.cassatie, Rechtsmiddelzaak.gering, this, k]

/-- **Een overtreding van een gemeentelijke verordening kan altijd tot de Hoge Raad komen**, hoe laag de boete ook is; of rechtstreeks (art. 404 lid 4), of
na het hof (art. 427 lid 3). -/
theorem art427_verordening (z : Rechtsmiddelzaak) (h : z.verordening = true) (o : z.soort = .overtreding) (v : z.geheelVrijgesproken = false) :
    z.cassatie = true ∧ (z.hogerBeroep true = true ∨ z.sprongcassatie true = true) := by
  refine ⟨by simp [Rechtsmiddelzaak.cassatie, h], ?_⟩
  cases hb : z.hogerBeroep true with
  | true => exact .inl rfl
  | false =>
    refine .inr ?_
    have g : z.gering 50 = true := by
      simp only [Rechtsmiddelzaak.hogerBeroep, v, o] at hb
      revert hb
      cases z.gering 50 <;> simp
    simp [Rechtsmiddelzaak.sprongcassatie, o, g, hb, h]

/-- Art. 427 lid 4: hoger beroep van een ander schorst de cassatie; een nieuwe inhoudelijke uitspraak doet haar vervallen. -/
@[artikel "427" 4]
def art427_vervalt (hogerBeroepIngesteld inhoudelijkeUitspraak : Bool) : Bool := hogerBeroepIngesteld && inhoudelijkeUitspraak

/-- Art. 428, 429 en 431: tussenbeslissingen alleen samen met de einduitspraak; een deel van het arrest kan; schending van op straffe van nietigheid
voorgeschreven vormen geeft vernietiging, in het arrest en in de loop van het geding. -/
@[artikel "428", artikel "429", artikel "431"]
def art431_vernietigbaar (vormOpNietigheid verzuimd : Bool) : Bool := vormOpNietigheid && verzuimd

/-- Art. 432a: stukken gaan elektronisch, tenzij de wet of de Hoge Raad anders bepaalt. -/
@[artikel "432a"]
def art432a_elektronisch (andersBepaald : Bool) : Bool := !andersBepaald

/-- Art. 433 lid 1 en 2: na cassatie van alleen het openbaar ministerie krijgt de verdachte, na aanzegging in persoon of bekendheid, alsnog veertien
dagen. -/
@[artikel "433" 1, artikel "433" 2]
def art433_alsnogTot (aangezegdOfBekend : Dag) : Dag := uitersteDag aangezegdOfBekend 14

/-- Art. 433 lid 3 en 4: benadeelde partij en verzoekend slachtoffer horen binnen veertien dagen van beroep; het slachtoffer ook van intrekking. -/
@[artikel "433" 3, artikel "433" 4]
def art433_bericht (gevoegd verzoekSlachtoffer intrekking : Bool) : Bool := verzoekSlachtoffer || (gevoegd && !intrekking)

/-- Art. 434: de stukken gaan pas naar de Hoge Raad als de beroepstermijn van de verdachte voorbij is en hij van de cassatie weet. Hoe zij worden verstrekt,
bepaalt sinds 1 juli 2025 de Hoge Raad zelf (lid 1). -/
@[artikel "434" 1, artikel "434" 2, artikel "434" 3]
def art434_inzenden (alleenOM appeltermijnVerdachteOpen verdachteWeet : Bool) : Bool := !alleenOM || (!appeltermijnVerdachteOpen && verdachteWeet)

/-- Wie een schriftuur indient (art. 437). -/
@[artikel "437" 1, artikel "437" 2, artikel "437" 3]
inductive Cassatiepartij where
  | openbaarMinisterie
  | verdachte
  | benadeeldePartij
  deriving DecidableEq, Repr

/-- Art. 437: de termijn in maanden na de aanzegging of kennisgeving van art. 435. -/
@[artikel "435" 1, artikel "435" 2, artikel "435" 3, artikel "437" 1, artikel "437" 2, artikel "437" 3]
def Cassatiepartij.maanden : Cassatiepartij → Nat
  | .openbaarMinisterie | .benadeeldePartij => 1
  | .verdachte => 2

/-- Art. 437: de laatste dag voor de schriftuur, met een maand als dertig dagen (art. 136). -/
@[artikel "437" 1, artikel "437" 2, artikel "437" 3]
def Cassatiepartij.schriftuurTot (p : Cassatiepartij) (aangezegd : Dag) : Dag := uitersteDag aangezegd (art136_maand p.maanden)

/-- Art. 437: is het beroep ontvankelijk? Zonder tijdige schriftuur door een raadsman niet. Voor de benadeelde partij is de schriftuur een
bevoegdheid: zonder schriftuur gebeurt haar niets. -/
@[artikel "437" 1, artikel "437" 2, artikel "437" 3]
def Cassatiepartij.ontvankelijk (tijdigeSchriftuur : Bool) : Cassatiepartij → Bool
  | .benadeeldePartij => true
  | _ => tijdigeSchriftuur

/-- **Tegen een arrest heeft de verdachte zestig dagen voor zijn middelen, tegen een beschikking dertig** (art. 437 lid 2 tegenover 447 lid 5). -/
theorem art437_tegenBeschikking : art136_maand Cassatiepartij.verdachte.maanden = 60 ∧ art136_maand 1 = 30 := by decide

/-- Art. 436: de rechtsdag valt na de schriftuurtermijn; de verdachte of zijn raadsman en het slachtoffer op verzoek krijgen bericht. -/
@[artikel "436" 1, artikel "436" 2, artikel "436" 3]
def art436_rechtsdagMogelijk (p : Cassatiepartij) (aangezegd rechtsdag : Dag) : Bool := decide (p.schriftuurTot aangezegd < rechtsdag)

/-- Art. 438: de zaak begint enkelvoudig en gaat naar de meervoudige kamer bij mondelinge toelichting, voor de uitspraak (behalve niet-ontvankelijkheid
zonder schriftuur, art. 440 lid 3) of als dat wenselijk is. -/
@[artikel "438" 1, artikel "438" 2, artikel "438" 3, artikel "440" 3]
def art438_meervoudig (mondelingeToelichting uitspraak zonderSchriftuur wenselijk : Bool) : Bool :=
  mondelingeToelichting || (uitspraak && !zonderSchriftuur) || wenselijk

/-- Art. 439: de procureur-generaal concludeert, tenzij er geen tijdige schriftuur is. Raadsman en advocaat reageren binnen twee weken. -/
@[artikel "439" 1, artikel "439" 2, artikel "439" 3, artikel "439" 4, artikel "439" 5]
def art439_reactieTot (afschriftVerzonden : Dag) : Dag := uitersteDag afschriftVerzonden (weken 2)

/-- Wat de Hoge Raad doet (art. 440 lid 1 en 2). -/
@[artikel "440" 1, artikel "440" 2]
inductive Cassatieuitkomst where
  | nietOntvankelijk
  | verwerpen
  /-- Vernietigen en zelf afdoen. -/
  | zelfAfdoen
  /-- Vernietigen en terug- of verwijzen naar een (ander) gerechtshof. -/
  | naarHof
  deriving DecidableEq, Repr

/-- Art. 440 lid 1 en 2, 441: de volgorde. Zelf afdoen als er geen nieuw feitenonderzoek nodig is; ontbrekende wetsartikelen kan hij zelf aanvullen
(art. 441). -/
@[artikel "440" 1, artikel "440" 2, artikel "441"]
def art440_uitkomst (ontvankelijk grond nieuwFeitenonderzoek : Bool) : Cassatieuitkomst :=
  if !ontvankelijk then .nietOntvankelijk else if !grond then .verwerpen else if nieuwFeitenonderzoek then .naarHof else .zelfAfdoen

/-- **Na vernietiging van een vonnis van de rechtbank gaat de zaak naar het hof**, ook als er geen hoger beroep openstond (art. 440 lid 2 onder a):
zo krijgt een APV-zaak van € 50 alsnog een behandeling bij het hof. Een arrest gaat bij verwijzing naar een ander hof (onder b); terugwijzen kan ook. -/
@[artikel "440" 2]
def art440_magNaar (vonnisVanRechtbank zelfdeHof : Bool) : Bool := vonnisVanRechtbank || !zelfdeHof

/-- Art. 442–444: ondertekend en openbaar uitgesproken; het arrest gaat naar het openbaar ministerie, en bericht naar verdachte, benadeelde partij en
verzoekend slachtoffer. -/
@[artikel "442" 1, artikel "442" 2, artikel "443", artikel "444" 1, artikel "444" 2, artikel "444" 3, artikel "444" 4]
def art444_bericht (verdachte gevoegd slachtofferVerzoekt : Bool) : Bool := verdachte || gevoegd || slachtofferVerzoekt

/-- Art. 456: cassatie in het belang der wet, door de procureur-generaal, als geen gewoon rechtsmiddel meer openstaat. -/
@[artikel "456" 1, artikel "456" 2, artikel "456" 3, artikel "456" 4]
def art456_mogelijk (doorPG gewoonRechtsmiddelOpen : Bool) : Bool := doorPG && !gewoonRechtsmiddelOpen

end Wetgeving.WetboekVanStrafvordering
