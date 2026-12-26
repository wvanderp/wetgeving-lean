import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bedrijfshulpverlening
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Verval

/-!
# Arbeidsomstandighedenwet, hoofdstuk 1 (art. 1 en 2): vrijwilligers, ongevallen en waar de wet geldt

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>

Wie werkgever en werknemer zijn (art. 1), staat in `H03/Bedrijfshulpverlening.lean`.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open WetboekVanStrafrecht (Transactievoorwaarde)

/-! ## Vrijwilliger (art. 1 lid 1) -/

/-- Waarom iemand onbetaald werkt (art. 1 lid 1, vrijwilliger, onder a–c). -/
@[artikel "1" 1]
inductive Arbeidsreden where
  | eigenKeuze
  /-- a: ter voorbereiding op beroepsmatige arbeid, zoals een stage. -/
  | voorbereidingBeroep
  /-- b: een taakstraf. -/
  | taakstraf
  /-- b: een voorwaarde om vervolging te voorkomen (art. 74 lid 2 onder f Wetboek van Strafrecht). -/
  | transactie (v : Transactievoorwaarde)
  /-- b: een project voor jeugdigen (art. 77e Wetboek van Strafrecht). -/
  | haltproject
  /-- c: in een gevangenis, tbs-kliniek of jeugdinrichting (art. 16 lid 6 onder c). -/
  | inrichting
  deriving DecidableEq, Repr

/-- Art. 1 lid 1, vrijwilliger, onder a–c: deze persoon is geen vrijwilliger in de zin van de wet. Van de voorwaarden van art. 74 telt alleen onderdeel f, onbetaalde arbeid of een
leerproject. -/
@[artikel "1" 1]
def Arbeidsreden.uitgezonderd : Arbeidsreden → Bool
  | .eigenKeuze => false
  | .transactie v => match v with | .arbeidOfLeerproject .. => true | _ => false
  | _ => true

/-- Iemand die werkt zonder arbeidsovereenkomst (art. 1 lid 1, vrijwilliger). -/
@[artikel "1" 1]
structure Onbetaalde where
  /-- "niet bij wijze van beroep" -/
  nietBijWijzeVanBeroep : Bool
  /-- Voor een lichaam dat niet onder de vennootschapsbelasting valt. -/
  lichaamZonderVennootschapsbelasting : Bool
  sportorganisatie : Bool := false
  /-- Werknemer in de zin van art. 2 Wet op de loonbelasting 1964, bijvoorbeeld door een te hoge vergoeding. -/
  werknemerLoonbelasting : Bool := false
  reden : Arbeidsreden := .eigenKeuze
  deriving DecidableEq, Repr

vereist WetOpDeLoonbelasting1964 art "2" voor Onbetaalde omdat "art. 1 lid 1: een vrijwilliger is geen werknemer voor de loonbelasting"

/-- Art. 1 lid 1: vrijwilliger. -/
@[artikel "1" 1]
def Onbetaalde.vrijwilliger (o : Onbetaalde) : Bool :=
  o.nietBijWijzeVanBeroep && (o.lichaamZonderVennootschapsbelasting || o.sportorganisatie) && !o.werknemerLoonbelasting && !o.reden.uitgezonderd

/-- Art. 1 lid 2: iemand die onder gezag werkt zonder arbeidsovereenkomst, is werknemer, tenzij hij vrijwilliger is. -/
@[artikel "1" 2]
def Onbetaalde.werknemer (o : Onbetaalde) : Bool := art1_werknemer (.onderGezag o.vrijwilliger)

/-- **Wie een taakstraf in het park uitvoert, is beschermd als een werknemer**, en een stagiair ook. De buurvrouw die er uit vrije wil helpt, is dat niet. -/
theorem taakgestrafte_beschermd (o : Onbetaalde) : (o.reden.uitgezonderd = true → o.werknemer = true) ∧
    (Onbetaalde.mk true true false false .eigenKeuze).werknemer = false := by
  refine ⟨fun h => ?_, by decide⟩
  simp [Onbetaalde.werknemer, art1_werknemer, Onbetaalde.vrijwilliger, h]

/-- **Bij een gewoon bedrijf bestaan geen vrijwilligers.** Wie daar gratis onder gezag meehelpt, is werknemer, tenzij het een sportorganisatie is. -/
theorem commercieel_geenVrijwilliger (b l : Bool) (r : Arbeidsreden) : (Onbetaalde.mk b false false l r).werknemer = true := by
  simp [Onbetaalde.werknemer, art1_werknemer, Onbetaalde.vrijwilliger]

/-- Schadevergoeding betalen om vervolging te voorkomen is geen arbeid, werken wel. -/
theorem transactie_alleenArbeid (v : Transactievoorwaarde) : (Arbeidsreden.transactie v).uitgezonderd = true ↔ ∃ u m, v = .arbeidOfLeerproject u m := by
  cases v <;> simp [Arbeidsreden.uitgezonderd]

/-! ## Arbeidsongeval en psychosociale belasting (art. 1 lid 1) -/

/-- Een gebeurtenis op het werk (art. 1 lid 1, arbeidsongeval). -/
@[artikel "1" 1]
structure Gebeurtenis where
  /-- Overkomen aan een werknemer, in verband met het werk. -/
  werknemerDoorArbeid : Bool
  ongewildEnPlotseling : Bool
  /-- Vrijwel meteen schade aan de gezondheid, met ziekteverzuim. -/
  schadeMetVerzuim : Bool
  /-- Vrijwel meteen de dood. -/
  dood : Bool
  deriving DecidableEq, Repr

/-- Art. 1 lid 1: arbeidsongeval. -/
@[artikel "1" 1]
def Gebeurtenis.arbeidsongeval (g : Gebeurtenis) : Bool := g.werknemerDoorArbeid && g.ongewildEnPlotseling && (g.schadeMetVerzuim || g.dood)

/-- **Langzaam ziek worden is geen ongeval.** Een burn-out of een versleten rug is dat niet; die kan wel een beroepsziekte zijn (art. 9 lid 3). -/
theorem langzaam_geenOngeval (w s d : Bool) : (Gebeurtenis.mk w false s d).arbeidsongeval = false := by simp [Gebeurtenis.arbeidsongeval]

/-- Wat psychosociale arbeidsbelasting kan veroorzaken (art. 1 lid 1). -/
@[artikel "1" 1]
inductive Belastingfactor where
  /-- a -/ | agressieOfGeweld
  /-- b -/ | onderscheid
  /-- c -/ | pesten
  /-- d -/ | seksueleIntimidatie
  /-- e -/ | werkdruk
  /-- "waaronder in ieder geval": een andere factor, als die stress teweegbrengt. -/
  | andere (stress : Bool)
  deriving DecidableEq, Repr

/-- Art. 1 lid 1: psychosociale arbeidsbelasting. De genoemde factoren tellen altijd. -/
@[artikel "1" 1]
def Belastingfactor.psychosociaal : Belastingfactor → Bool
  | .andere stress => stress
  | _ => true

/-! ## Waar de wet geldt (art. 2) -/

/-- Waar en door wie wordt gewerkt (art. 2). -/
@[artikel "2"]
inductive Arbeidsgebied where
  | nederland
  /-- a: de exclusieve economische zone, zoals bij een windpark op zee. -/
  | exclusieveEconomischeZone
  /-- b: leerlingen en studenten; `vergelijkbaar`: met arbeid in de beroepspraktijk. -/
  | onderwijs (vergelijkbaar : Bool)
  /-- c: aan boord van een zeeschip; `nederlandseVlag`: dat volgens voor Nederland geldende regels de vlag van het Koninkrijk mag voeren. -/
  | zeeschip (nederlandseVlag : Bool)
  /-- d: aan boord van een vliegtuig; `nederlandseWerkgever`: voor een in Nederland gevestigde werkgever. -/
  | luchtvaartuig (nederlandseWerkgever : Bool)
  | buitenland
  deriving DecidableEq, Repr

/-- Art. 2 met art. 16 lid 4: de wet geldt. `uitgezonderd`: een algemene maatregel van bestuur zet haar voor deze arbeid opzij. Dat kan bij schepen, vliegtuigen, onderwijs en in de
economische zone; voor gewone arbeid in Nederland noemt art. 16 lid 4 ook voertuigen, militaire dienst en mijnbouw. -/
@[artikel "2", artikel "16" 4]
def Arbeidsgebied.wetGeldt (uitgezonderd : Bool) (g : Arbeidsgebied) : Bool :=
  !uitgezonderd && match g with
    | .nederland | .exclusieveEconomischeZone => true
    | .onderwijs x | .zeeschip x | .luchtvaartuig x => x
    | .buitenland => false

vereist Arbeidsomstandighedenbesluit voor Arbeidsgebied.wetGeldt omdat "art. 16 lid 4: voor welke arbeid de wet (deels) niet geldt"

/-- **De Nederlandse wet vaart mee, maar reist niet mee naar kantoor.** Op een schip onder Nederlandse vlag geldt zij in elke oceaan, voor een kantoor in het buitenland nooit. -/
theorem wet_vaartMee (u : Bool) : (Arbeidsgebied.zeeschip true).wetGeldt false = true ∧ Arbeidsgebied.buitenland.wetGeldt u = false := by cases u <;> decide

/-- Een les achter een schoolbank valt buiten de wet, een praktijkles aan de draaibank niet. -/
theorem onderwijs_praktijk (v : Bool) : (Arbeidsgebied.onderwijs v).wetGeldt false = v := by cases v <;> rfl

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Vrijwilliger is alleen wie niet beroepsmatig werkt, voor een lichaam zonder vennootschapsbelasting of een sportclub, geen werknemer voor de loonbelasting is, en er zelf voor koos. -/
theorem vrijwilliger_elkeEis (b l s w : Bool) (r : Arbeidsreden) : (Onbetaalde.mk b l s w r).vrijwilliger = true ↔ b = true ∧ (l = true ∨ s = true) ∧ w = false ∧ r.uitgezonderd = false := by
  cases b <;> cases l <;> cases s <;> cases w <;> simp [Onbetaalde.vrijwilliger]

/-- Alleen eigen keuze en een voorwaarde zonder werk laten iemand vrijwilliger zijn. -/
theorem reden_welke : [Arbeidsreden.eigenKeuze, .voorbereidingBeroep, .taakstraf, .transactie (.arbeidOfLeerproject 40 3), .transactie .schadevergoeding, .haltproject, .inrichting].map (·.uitgezonderd) =
    [false, true, true, true, false, true, true] := by decide

/-- Een arbeidsongeval overkomt een werknemer door zijn werk, plotseling, met verzuim of de dood als gevolg. -/
theorem arbeidsongeval_elkeEis (w p s d : Bool) : (Gebeurtenis.mk w p s d).arbeidsongeval = true ↔ w = true ∧ p = true ∧ (s = true ∨ d = true) := by
  cases w <;> cases p <;> cases s <;> cases d <;> decide

/-- Waar de wet geldt, en waar het van de vlag of de werkgever afhangt. Een besluit kan haar overal opzijzetten. -/
theorem gebied_overzicht (x : Bool) (g : Arbeidsgebied) : [Arbeidsgebied.nederland, .exclusieveEconomischeZone, .zeeschip x, .luchtvaartuig x, .buitenland].map (·.wetGeldt false) = [true, true, x, x, false] ∧
    g.wetGeldt true = false := ⟨by cases x <;> decide, by simp [Arbeidsgebied.wetGeldt]⟩

end Wetgeving.Arbeidsomstandighedenwet
