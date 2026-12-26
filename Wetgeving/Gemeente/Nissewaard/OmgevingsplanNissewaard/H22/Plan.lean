import Basis.Verwijzing
import Wetgeving.Rijk.InvoeringswetOmgevingswet.H04.Omgevingsplan
import Wetgeving.Rijk.InvoeringsbesluitOmgevingswet.H07.Opslag

/-!
# Omgevingsplan gemeente Nissewaard

Bron: Gemeenteblad 2026, 505849 (19 november 2026), de tekst die sinds 17 december 2026 geldt. De gebruikte artikelen van hoofdstuk 22
luiden als in de tekst van 2024 (Gemeenteblad 2024, 104589).

Het plan bestaat uit:

* oude besluiten (bestemmingsplannen, beheersverordeningen; Invoeringswet Omgevingswet art. 4.6). Die
  verschillen per perceel en staan niet in de plantekst. Zij zijn hier **invoer** (`LokaalDeel`);
* de rijksregels van hoofdstuk 22 (bruidsschat), hieronder ingevuld;
* het nieuwe deel. Tot juni 2026 was dat leeg. Sindsdien gelden twee wijzigingen, elk voor één gebied: hoofdstuk 22a
  (bedrijventerrein Halfweg) en 22b (Galileilaan). Hun regels per perceel zijn ook invoer. De wijziging van november 2026 voegt
  alleen titels van lege hoofdstukken toe.
-/

namespace Wetgeving.OmgevingsplanNissewaard

open Wetgeving.Omgevingswet (Planregel Omgevingsplan art2_4_strijdMetOmgevingsplan)
open Wetgeving.InvoeringsbesluitOmgevingswet
open Wetgeving.WetRuimtelijkeOrdening (RuimtelijkBesluit Voorbereidingsbesluit)

/-- Het gebruik van een locatie waarover de APV aan het omgevingsplan toetst. -/
inductive Gebruik where
  /-- APV 2:28b lid 1 onder a. -/
  | openbareInrichting
  /-- APV 2:37b lid 3 onder b. -/
  | kamerverhuurbedrijf
  /-- APV 2:38 lid 5 en 2:38a lid 5: vestiging of exploitatie van een (aangewezen) bedrijf. -/
  | bedrijf
  /-- APV 2:39 lid 3 onder b. -/
  | speelgelegenheid
  /-- APV 3:7 lid 1 onder k en 3:9 lid 1 onder g. -/
  | seksbedrijf
  /-- APV 5:18 leden 3 en 6. -/
  | standplaats
  /-- APV 5:23 lid 3. -/
  | snuffelmarkt
  /-- APV 4:18 lid 1: recreatief nachtverblijf in kampeermiddelen. -/
  | kamperen
  | ander
  deriving DecidableEq, Repr

/-- Een activiteit, met de feiten waaraan de planregels toetsen. -/
structure Activiteit where
  gebruik : Gebruik
  feiten : Activiteitfeiten
  /-- De geluidniveaus op geluidgevoelige gebouwen. -/
  geluid : List Geluid := []
  festiviteit : Option Festiviteit := none
  /-- Art. 22.73: naleving kan tijdens de festiviteit redelijkerwijs worden gevergd. -/
  nalevingTeVergen : Bool := false
  sportverlichting : Option Sportverlichting := none

/-- Art. 22.63 en 22.73. APV 4:5 regelt onversterkte muziek, zodat die meetelt (art. 22.70 lid 1
onder i). De APV wijst geen concentratiegebied met eigen waarden aan (art. 22.67). -/
@[artikel "22.63"]
def art22_63_voldoet (a : Activiteit) : Bool :=
  a.geluid.all fun g =>
    !art22_63_overtreding a.feiten true none a.festiviteit a.nalevingTeVergen g

/-- De bruidsschatregels met een toetsbare eis. De zorgplichten staan er niet bij: of iemand genoeg
doet, volgt niet uit het plan (zie `bruidsschat_voorziet` voor de vraag of zij gelden).
`planGaatVoor`: art. 22.1 lid 1, op deze locatie is de regel in strijd met een ouder plan. -/
def rijksregels {L : Type} (planGaatVoor : L → Bool) : List (Planregel L Activiteit) :=
  [ { bron := "Omgevingsplan gemeente Nissewaard art. 22.63", geldtOp := fun l => !planGaatVoor l
      werking := .voorwaarde (fun a => par22_3_4_regelt a.feiten) art22_63_voldoet },
    { bron := "Omgevingsplan gemeente Nissewaard art. 22.239", geldtOp := fun l => !planGaatVoor l
      werking := .voorwaarde
        (fun a => art22_41_vanToepassing a.feiten && a.sportverlichting.isSome)
        (fun a => !a.sportverlichting.any art22_239_overtreding) } ]

/-- Een wijziging van het omgevingsplan met eigen regels voor een gebied. -/
structure Wijziging (L : Type) where
  hoofdstuk : String
  inwerkingtreding : Datum
  regels : List (Planregel L Activiteit)

/-- Hoofdstuk 22a, uitbreiding bedrijventerrein Halfweg: vastgesteld op 6 mei 2026, bekendgemaakt op 20 mei (Gemeenteblad 2026, 231121) en
vier weken later in werking. Of iemand om schorsing heeft gevraagd, waardoor dat later werd, is niet nagegaan. -/
def hoofdstuk22a {L : Type} (regels : List (Planregel L Activiteit)) : Wijziging L := ⟨"22a", ⟨2026, 6, 17⟩, regels⟩

/-- Hoofdstuk 22b, woningen en een gezondheidscentrum aan de Galileilaan (Gemeenteblad 2026, 231107); datums als bij 22a. -/
def hoofdstuk22b {L : Type} (regels : List (Planregel L Activiteit)) : Wijziging L := ⟨"22b", ⟨2026, 6, 17⟩, regels⟩

/-- Wat per perceel moet worden opgezocht in het Omgevingsloket ("Regels op de kaart"). -/
structure LokaalDeel (L : Type) where
  besluiten : List (RuimtelijkBesluit L Activiteit) := []
  voorbereidingsbesluiten : List (Voorbereidingsbesluit L Activiteit) := []
  /-- Art. 22.1 lid 1: een ouder plan wijkt op deze locatie af van de rijksregels. -/
  planGaatVoor : L → Bool := fun _ => false
  /-- Het nieuwe deel van het plan (`hoofdstuk22a`, `hoofdstuk22b`). -/
  wijzigingen : List (Wijziging L) := []

variable {L : Type}

/-- Het omgevingsplan op dag `nu`. Van het nieuwe deel tellen alleen wijzigingen die dan in werking zijn. -/
def plan (d : LokaalDeel L) (nu : Dag) : Omgevingsplan L Activiteit :=
  { oudeBesluiten := InvoeringswetOmgevingswet.art4_6_oudeBesluiten d.besluiten nu
    rijksregels := rijksregels d.planGaatVoor
    nieuwDeel := (d.wijzigingen.filter fun w => decide (w.inwerkingtreding.nr ≤ nu)).flatMap (·.regels) }

/-- Koppelpunt: strijd met het omgevingsplan (APV 2:28b, 2:37b, 2:38, 2:38a, 2:39, 3:7, 3:9, 5:18 lid
6 en 5:23 lid 3). Een voorbereidingsbesluit telt mee: het wijzigt het plan (Omgevingswet
art. 4.14 lid 2) of is er deel van (Invoeringswet art. 4.6 lid 1 onder p). -/
def strijdMetOmgevingsplan (d : LokaalDeel L) (nu : Dag) (l : L) (a : Activiteit) : Bool :=
  art2_4_strijdMetOmgevingsplan (plan d nu) l a ||
    d.voorbereidingsbesluiten.any fun v => InvoeringswetOmgevingswet.art4_103_strijd v nu l a

/-- Koppelpunt voor APV 5:18 lid 3: strijd met een plan of voorbereidingsbesluit van de Wro. -/
def strijdMetOudPlan (d : LokaalDeel L) (nu : Dag) (l : L) (a : Activiteit) : Bool :=
  WetRuimtelijkeOrdening.strijdMetPlan d.besluiten nu l a ||
    d.voorbereidingsbesluiten.any fun v => InvoeringswetOmgevingswet.art4_103_strijd v nu l a

/-- APV 5:18 lid 3 is naast lid 6 overbodig, behalve voor een exploitatieplan dat bij een
omgevingsvergunning hoort: alle andere strijd met een oud plan is strijd met het omgevingsplan. -/
theorem art5_18_lid3_volgt_uit_lid6 (d : LokaalDeel L) (nu : Dag) (l : L) (a : Activiteit)
    (hb : ∀ b ∈ d.besluiten,
      InvoeringswetOmgevingswet.art4_6_lid1_deelVanOmgevingsplan b.figuur = true)
    (h : strijdMetOudPlan d nu l a = true) : strijdMetOmgevingsplan d nu l a = true := by
  simp only [strijdMetOudPlan, Bool.or_eq_true] at h
  simp only [strijdMetOmgevingsplan, Bool.or_eq_true]
  rcases h with h | h
  · exact .inl (InvoeringswetOmgevingswet.art4_6_strijd_oud_plan_is_strijd_omgevingsplan
      d.besluiten nu (plan d nu) rfl hb l a h)
  · exact .inr h

/-- Koppelpunt voor APV 4:18 lid 1: een kampeerterrein "dat als zodanig in het omgevingsplan is
bestemd of mede bestemd": een functietoedeling op deze locatie laat kamperen toe. -/
def kampeerterreinBestemd (d : LokaalDeel L) (nu : Dag) (l : L) : Bool :=
  (plan d nu).regels.any fun r => r.geldtOp l && match r.werking with
    | .functie toegelaten =>
        toegelaten { gebruik := .kamperen, feiten := { plaats := .openErfOfTerrein } }
    | _ => false

/-- De rijksregels bestemmen niets: zonder oud plan of wijziging is er nergens een kampeerterrein. -/
theorem kampeerterrein_alleen_door_plan (d : LokaalDeel L) (h : d.besluiten = []) (hw : d.wijzigingen = []) (nu : Dag)
    (l : L) : kampeerterreinBestemd d nu l = false := by
  simp [kampeerterreinBestemd, plan, h, hw, InvoeringswetOmgevingswet.art4_6_oudeBesluiten,
    Omgevingsplan.regels, rijksregels]

/-- Voorbeeld met een verzonnen bestemmingsplan "Centrum" dat op perceel 1 alleen horeca toelaat:
een café mag er, een standplaats niet. Op perceel 2 geldt dat plan niet. -/
theorem voorbeeld_bestemmingsplan :
    let d : LokaalDeel Nat := { besluiten := [
      { figuur := .bestemmingsplan, inwerkingtreding := 0
        regels := [{ bron := "voorbeeld", geldtOp := (· == 1)
                     werking := .functie fun a => a.gebruik == .openbareInrichting }] }] }
    let a (g : Gebruik) : Activiteit := { gebruik := g, feiten := { plaats := .bouwwerk } }
    strijdMetOmgevingsplan d 10 1 (a .openbareInrichting) = false ∧
    strijdMetOmgevingsplan d 10 1 (a .standplaats) = true ∧
    strijdMetOmgevingsplan d 10 2 (a .standplaats) = false := by decide

/-- **Een oud bestemmingsplan is niet meer het laatste woord.** Verzonnen voorbeeld: aan de Galileilaan laat hoofdstuk 22b op perceel 1
alleen wonen toe. Een café mocht er volgens het oude plan; sinds 17 juni 2026 is het in strijd met het omgevingsplan. -/
theorem voorbeeld_galileilaan :
    let d : LokaalDeel Nat := {
      besluiten := [{ figuur := .bestemmingsplan, inwerkingtreding := 0
                      regels := [{ bron := "voorbeeld", geldtOp := (· == 1)
                                   werking := .functie fun a => a.gebruik == .openbareInrichting }] }]
      wijzigingen := [hoofdstuk22b [{ bron := "voorbeeld", geldtOp := (· == 1), werking := .functie fun _ => false }]] }
    let cafe : Activiteit := { gebruik := .openbareInrichting, feiten := { plaats := .bouwwerk } }
    strijdMetOmgevingsplan d (Datum.nr ⟨2026, 6, 16⟩) 1 cafe = false ∧
    strijdMetOmgevingsplan d (Datum.nr ⟨2026, 6, 17⟩) 1 cafe = true := by decide

/-- Een wijziging voor een ander gebied verandert niets: hoofdstuk 22a (Halfweg) raakt een perceel waar geen van haar regels geldt niet. -/
theorem wijziging_anderGebied (d : LokaalDeel L) (rs : List (Planregel L Activiteit)) (nu : Dag) (l : L) (a : Activiteit)
    (h : ∀ r ∈ rs, r.geldtOp l = false) (hd : d.wijzigingen = []) :
    strijdMetOmgevingsplan { d with wijzigingen := [hoofdstuk22a rs] } nu l a = strijdMetOmgevingsplan d nu l a := by
  have hr : (rs.any fun r => r.strijdig l a) = false := by
    simp only [List.any_eq_false]
    intro r hm
    simp [Omgevingswet.Planregel.strijdig, h r hm]
  simp only [strijdMetOmgevingsplan, art2_4_strijdMetOmgevingsplan, Omgevingsplan.regels, plan, hd]
  by_cases hn : (⟨2026, 6, 17⟩ : Datum).nr ≤ nu <;>
    simp [hoofdstuk22a, hn, List.any_append, hr]

/-- Ook geluid kan strijd met het plan opleveren: een openbare inrichting die 60 dB(A) in de avond op
de gevel van een woning geeft, is ermee in strijd, zonder dat een bestemmingsplan nodig is. -/
theorem voorbeeld_geluid :
    strijdMetOmgevingsplan ({} : LokaalDeel Unit) 10 ()
      { gebruik := .openbareInrichting, feiten := { plaats := .bouwwerk, milieubelastend := true }
        geluid := [{ meetplaats := .gevel, grootheid := .LArLT, periode := .avond, niveau := 60 }] }
      = true := by decide

end Wetgeving.OmgevingsplanNissewaard
