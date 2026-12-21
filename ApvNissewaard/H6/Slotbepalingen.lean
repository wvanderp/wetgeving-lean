import ApvNissewaard.Basis.Besluit
import ApvNissewaard.H4.Kalender
import ApvNissewaard.H6.Artikellijst
import wetgeving.Grondwet.H01.Grondrechten
import wetgeving.Gemeentewet.H09.Raad

/-!
# Hoofdstuk 6 — Art. 6:2–6:7 Toezicht, binnentreden, overgangs- en slotbepalingen

Brontekst: `bron/tekst/H6.md`. Art. 6:1 (strafbepaling) staat in `Strafbepaling.lean`.
-/

namespace Apv.H6

open Apv

/-! ## APV 6:2 Toezichthouders -/

/-- De functie van een persoon, voor zover relevant voor APV 6:2 lid 1. -/
inductive Functie where
  /-- "functionarissen van de Nationale Politie" -/
  | politie
  /-- buitengewoon opsporingsambtenaar (boa); `inDienstGemeente` = in dienst van de gemeente
  Nissewaard. -/
  | boa (inDienstGemeente : Bool)
  | overig
  deriving DecidableEq, Repr

/-- Een persoon die mogelijk toezichthouder is. `aangewezenDoor` = het bestuursorgaan dat hem
bij besluit als toezichthouder heeft aangewezen (6:2 lid 2), als dat zo is. -/
structure Persoon where
  functie : Functie
  aangewezenDoor : Option Bestuursorgaan := none
  deriving DecidableEq, Repr

/-- APV 6:2 lid 1: politie en boa's in dienst van de gemeente Nissewaard zijn toezichthouder. -/
def art6_2_lid1 (p : Persoon) : Bool :=
  match p.functie with
  | .politie => true
  | .boa true => true
  | _ => false

/-- APV 6:2 lid 2: personen aangewezen bij besluit van het college of de burgemeester. -/
def art6_2_lid2 (p : Persoon) : Bool :=
  match p.aangewezenDoor with
  | some .college | some .burgemeester => true
  | _ => false

/-- APV 6:2: met het toezicht op de naleving van de APV belast. -/
def art6_2_toezichthouder (p : Persoon) : Bool := art6_2_lid1 p || art6_2_lid2 p

/-- APV 6:2. Voor een aangewezen persoon moet het besluit gelden op het beoordeelde
moment en het betrokken APV-voorschrift omvatten. -/
def art6_2_toezichtOpVoorschrift (p : Persoon) (besluitGeldtEnOmvatVoorschrift : Bool) : Bool :=
  art6_2_lid1 p || (art6_2_lid2 p && besluitGeldtEnOmvatVoorschrift)

/-- Een aanwijzing door de gemeenteraad maakt niemand toezichthouder (6:2 lid 2 noemt alleen
college en burgemeester). -/
theorem art6_2_raad_wijst_niet_aan (f : Functie) :
    art6_2_toezichthouder ⟨f, some .gemeenteraad⟩ = art6_2_toezichthouder ⟨f, none⟩ := by
  cases f <;> rfl

/-- Een boa die niet bij de gemeente Nissewaard in dienst is, is alleen toezichthouder als hij
is aangewezen (lid 2). -/
theorem art6_2_externe_boa (a : Option Bestuursorgaan) :
    art6_2_toezichthouder ⟨.boa false, a⟩ = art6_2_lid2 ⟨.boa false, a⟩ := rfl

example : art6_2_toezichthouder ⟨.politie, none⟩ = true := by decide
example : art6_2_toezichthouder ⟨.boa true, none⟩ = true := by decide
example : art6_2_toezichthouder ⟨.boa false, none⟩ = false := by decide
example : art6_2_toezichthouder ⟨.overig, some .burgemeester⟩ = true := by decide

/-! ## APV 6:3 Binnentreden woningen -/

/-- De belangen die APV 6:3 noemt. Volgens de tekst: "openbare orde of veiligheid of
bescherming van het leven of de gezondheid van personen". -/
inductive Art6_3_Belang where
  | openbareOrde
  | veiligheid
  | levenOfGezondheid
  deriving DecidableEq, Repr

/-- Een situatie waarin iemand een woning wil binnentreden. Waartoe een voorschrift "strekt" is
een **open norm** (`voorschriftStrektTot`): parameter, geen definitie. -/
structure Art6_3_Situatie where
  persoon : Persoon
  /-- Een eventueel aanwijzingsbesluit is geldig en omvat toezicht op dit voorschrift. -/
  aanwijzingGeldtEnOmvatVoorschrift : Bool
  /-- De persoon is belast met de opsporing van overtreding van dit voorschrift. -/
  belastMetOpsporing : Bool
  /-- Het voorschrift is bij of krachtens de APV gegeven. -/
  voorschriftBijOfKrachtensAPV : Bool
  woning : Bool
  /-- Het voorschrift strekt tot handhaving of bescherming van dit belang. -/
  voorschriftStrektTot : Art6_3_Belang → Bool
  /-- De bewoner geeft toestemming. -/
  toestemmingBewoner : Bool

/-- APV 6:3: bevoegd tot binnentreden in een woning **zonder** toestemming van de bewoner.

Dit is de bevoegdheidsgrondslag in de APV. De toepasselijke voorwaarden en
vormvereisten volgen mede uit de Algemene wet op het binnentreden. -/
def art6_3_bevoegd (s : Art6_3_Situatie) : Bool :=
  s.woning && s.voorschriftBijOfKrachtensAPV &&
    (art6_2_toezichtOpVoorschrift s.persoon s.aanwijzingGeldtEnOmvatVoorschrift ||
      s.belastMetOpsporing) &&
    (s.voorschriftStrektTot .openbareOrde || s.voorschriftStrektTot .veiligheid ||
      s.voorschriftStrektTot .levenOfGezondheid)

/-- De bevoegdheid hangt niet af van toestemming van de bewoner. -/
theorem art6_3_toestemming_irrelevant (s : Art6_3_Situatie) (b : Bool) :
    art6_3_bevoegd { s with toestemmingBewoner := b } = art6_3_bevoegd s := rfl

/-- Zonder toezichts- of opsporingstaak geen bevoegdheid. -/
theorem art6_3_toezicht_of_opsporing (s : Art6_3_Situatie)
    (ht : art6_2_toezichtOpVoorschrift s.persoon s.aanwijzingGeldtEnOmvatVoorschrift = false)
    (ho : s.belastMetOpsporing = false) :
    art6_3_bevoegd s = false := by
  simp [art6_3_bevoegd, ht, ho]

/-- Een voorschrift dat geen van de drie belangen dient (bijv. alleen het uiterlijk aanzien
van de gemeente), geeft geen bevoegdheid. -/
theorem art6_3_ander_belang (s : Art6_3_Situatie) (h : ∀ b, s.voorschriftStrektTot b = false) :
    art6_3_bevoegd s = false := by
  simp [art6_3_bevoegd, h]

example : art6_3_bevoegd ⟨⟨.politie, none⟩, false, false, true, true,
    fun b => b == .veiligheid, false⟩ = true := by decide

/-- De belangen van art. 149a Gemeentewet, in de termen van APV 6:3. De opsommingen zijn gelijk. -/
def art6_3_belangVan149a : Wetgeving.Gemeentewet.Art149a_Belang → Art6_3_Belang
  | .openbareOrde => .openbareOrde
  | .veiligheid => .veiligheid
  | .levenOfGezondheid => .levenOfGezondheid

/-- APV 6:3 blijft binnen art. 149a Gemeentewet: verleent 6:3 de bevoegdheid, dan strekt het
voorschrift tot een belang waarvoor de raad haar mag verlenen. Of het toezicht of de opsporing
het binnentreden "vereist", is een open norm; de raad heeft dat oordeel met 6:3 gegeven. -/
theorem art6_3_binnen_art149a (s : Art6_3_Situatie) (h : art6_3_bevoegd s = true) :
    Wetgeving.Gemeentewet.art149a_verleenbaar (s.voorschriftStrektTot ∘ art6_3_belangVan149a)
      true = true := by
  simp only [art6_3_bevoegd, Bool.and_eq_true] at h
  simp [Wetgeving.Gemeentewet.art149a_verleenbaar, art6_3_belangVan149a, h.2]

example : art6_3_bevoegd ⟨⟨.overig, some .college⟩, false, false, true, true,
    fun b => b == .veiligheid, false⟩ = false := by decide

/-! ### APV 6:3 en art. 12 Grondwet (huisrecht)

APV 6:3 is een geval "krachtens de wet" bepaald (de raad verleent de bevoegdheid op grond van
de Gemeentewet, zie art. 149a) en wijst de binnentreders aan. Dat vult alleen art. 12 lid 1
Grondwet in. De vormvereisten van lid 2 (legitimatie, mededeling van het doel) en het verslag
van lid 3 blijven gelden; de Algemene wet op het binnentreden werkt ze uit. -/

/-- Een binnentreden onder APV 6:3, in de termen van art. 12 Grondwet. -/
def art6_3_binnentreden (s : Art6_3_Situatie) (legitimatieVooraf doelMedegedeeld : Bool)
    (verslag : Wetgeving.Grondwet.Art12_Verslag) : Wetgeving.Grondwet.Art12_Binnentreden where
  woning := s.woning
  toestemmingBewoner := s.toestemmingBewoner
  gevalBijOfKrachtensWet := art6_3_bevoegd s
  aangewezenBijOfKrachtensWet := art6_3_bevoegd s
  legitimatieVooraf := legitimatieVooraf
  doelMedegedeeld := doelMedegedeeld
  verslag := verslag

/-- APV 6:3 vervult art. 12 lid 1 Grondwet: wie onder 6:3 bevoegd is, heeft een grondslag. -/
theorem art6_3_grondwet12_lid1 (s : Art6_3_Situatie) (l d : Bool)
    (v : Wetgeving.Grondwet.Art12_Verslag) (h : art6_3_bevoegd s = true) :
    Wetgeving.Grondwet.art12_lid1_grondslag (art6_3_binnentreden s l d v) = true := by
  simp [Wetgeving.Grondwet.art12_lid1_grondslag, art6_3_binnentreden, h]

/-- Bevoegd onder APV 6:3, met legitimatie, mededeling van het doel en een tijdig verslag: het
binnentreden is in overeenstemming met art. 12 Grondwet. -/
theorem art6_3_grondwet12 (s : Art6_3_Situatie) (h : art6_3_bevoegd s = true) :
    Wetgeving.Grondwet.art12_geoorloofd
      (art6_3_binnentreden s true true .zoSpoedigMogelijkVerstrekt) = true := by
  simp [Wetgeving.Grondwet.art12_geoorloofd, Wetgeving.Grondwet.art12_lid1_grondslag,
    Wetgeving.Grondwet.art12_lid2_vormNageleefd, Wetgeving.Grondwet.art12_lid3_verslagNageleefd,
    art6_3_binnentreden, h]

/-- De bevoegdheid uit APV 6:3 alleen is niet genoeg: zonder voorafgaande legitimatie is het
binnentreden in een woning zonder toestemming in strijd met art. 12 lid 2 Grondwet. -/
theorem art6_3_zonderLegitimatie (s : Art6_3_Situatie) (d : Bool)
    (v : Wetgeving.Grondwet.Art12_Verslag) (hw : s.woning = true)
    (ht : s.toestemmingBewoner = false) :
    Wetgeving.Grondwet.art12_geoorloofd (art6_3_binnentreden s false d v) = false :=
  Wetgeving.Grondwet.art12_lid2_vereist _ (by simp [Wetgeving.Grondwet.art12_zonderToestemming,
    art6_3_binnentreden, hw, ht]) rfl rfl

/-! ## APV 6:4 Intrekking oude verordening -/

/-- De verordeningen waar hoofdstuk 6 over spreekt. -/
inductive Verordening where
  /-- De voorganger van de APV 2020, geïdentificeerd als CVDR445575 versie 3. -/
  | apvNissewaardOud
  /-- Deze verordening (6:7). -/
  | apvNissewaard2020
  deriving DecidableEq, Repr

/-- APV 6:4: de oude APV Nissewaard wordt ingetrokken. -/
def art6_4_ingetrokken : Verordening → Bool
  | .apvNissewaardOud => true
  | .apvNissewaard2020 => false

theorem art6_4_alleen_oude : ∀ v, art6_4_ingetrokken v = true ↔ v = .apvNissewaardOud := by
  intro v; cases v <;> simp [art6_4_ingetrokken]

/-! ## APV 6:6 Inwerkingtreding -/

/-- APV 6:6: de oorspronkelijke verordening treedt in werking op de dag na bekendmaking.
Voor wijzigingen gelden de wijzigingsbesluiten. -/
def art6_6_inwerkingtreding (bekendmaking : Dag) : Dag := bekendmaking + 1

/-- APV 6:6: de verordening geldt op dag `d` vanaf de inwerkingtreding. -/
def art6_6_inWerking (bekendmaking d : Dag) : Prop := art6_6_inwerkingtreding bekendmaking ≤ d

instance (b d : Dag) : Decidable (art6_6_inWerking b d) := by
  unfold art6_6_inWerking; infer_instance

/-- Op de dag van bekendmaking zelf geldt de verordening nog niet; daarna wel. -/
theorem art6_6_na_bekendmaking (b d : Nat) : art6_6_inWerking b d ↔ b < d := by
  show b + 1 ≤ d ↔ b < d
  omega

/-- APV 6:6. Oorspronkelijke bekendmaking in Gemeenteblad 2020, 107666. -/
def art6_6_bekendmaking2020 : H4.Datum := ⟨2020, 4, 28⟩

/-- De oorspronkelijke inwerkingtreding is 29 april 2020. -/
example : art6_6_inwerkingtreding art6_6_bekendmaking2020.nr = (H4.Datum.mk 2020 4 29).nr :=
  by decide

/-- APV 6:4 en 6:6. De intrekking werkt vanaf de oorspronkelijke inwerkingtreding. -/
def art6_4_ingetrokkenOp (bekendmaking d : Dag) (v : Verordening) : Bool :=
  art6_4_ingetrokken v && decide (art6_6_inWerking bekendmaking d)

/-! ## APV 6:5 Overgangsbepaling -/

/-- Feiten over een besluit voor 6:5 lid 1. De geldigheidsgrenzen zijn dagen waarop het
besluit nog daadwerkelijk van kracht was, rekening houdend met eventuele intrekking.
Het dossier kwalificeert de oude en de overeenkomstige nieuwe grondslag. -/
structure Art6_5_OudBesluit where
  krachtensOudeAPV : Bool
  /-- Eerste en laatste dag waarop het besluit gold (`none` = onbepaald). -/
  geldigVan : Dag
  geldigTot : Option Dag
  /-- De nieuwe APV kent een overeenkomstig besluit (open norm). -/
  overeenkomstigBesluit : Bool

/-- Het oude besluit gold op dag `d`. -/
def Art6_5_OudBesluit.geldtOp (o : Art6_5_OudBesluit) (d : Dag) : Bool :=
  o.geldigVan ≤ d && (match o.geldigTot with | none => true | some t => d ≤ t)

/-- APV 6:5 lid 1: een oud besluit geldt als besluit krachtens deze verordening als het gold
op het moment van inwerkingtreding (6:6) en de nieuwe APV overeenkomstige besluiten kent. -/
def art6_5_lid1_geldtAlsNieuw (bekendmaking : Dag) (o : Art6_5_OudBesluit) : Bool :=
  o.krachtensOudeAPV && o.geldtOp (art6_6_inwerkingtreding bekendmaking) && o.overeenkomstigBesluit

/-- Een besluit dat al vóór de inwerkingtreding was verlopen, wordt niet omgezet. -/
theorem art6_5_lid1_verlopen (b t : Nat) (o : Art6_5_OudBesluit) (h : o.geldigTot = some t)
    (ht : t ≤ b) : art6_5_lid1_geldtAlsNieuw b o = false := by
  have hn : ¬ (b + 1 ≤ t) := by omega
  simp [art6_5_lid1_geldtAlsNieuw, Art6_5_OudBesluit.geldtOp, art6_6_inwerkingtreding, h, hn]

example : art6_5_lid1_geldtAlsNieuw 1 ⟨true, 0, some 2, true⟩ = true := by decide
example : art6_5_lid1_geldtAlsNieuw 1 ⟨false, 0, some 2, true⟩ = false := by decide

/-- Een grondslag uit 6:5 lid 2–9: een aanwijzingsbesluit en het artikel (en de leden) van de
nieuwe APV waarop het berust. `leden = []` = het hele artikel. -/
structure Art6_5_Grondslag where
  lid : Nat
  besluit : String
  art : ArtId
  leden : List Nat
  /-- Bij leden 4–5 wordt een afzonderlijk artikel van het aanwijzingsbesluit genoemd. -/
  besluitArtikel : Option Nat := none
  /-- ‘Mede’ in lid 6 houdt ruimte voor een overige grondslag. -/
  mede : Bool := false
  deriving DecidableEq, Repr

/-- APV 6:5 lid 2–9. -/
def art6_5_grondslagen : List Art6_5_Grondslag := [
  ⟨2, "Aanwijzingsbesluit aanplakborden", ⟨2, 42, .geen⟩, [5, 7], none, false⟩,
  ⟨3, "Aanwijzingsbesluit afwijkende sluitingstijden Nieuwjaarsnacht en Koningsnacht Nissewaard 2020",
    ⟨2, 30, .geen⟩, [], none, false⟩,
  ⟨4, "Aanwijzingsbesluit hondenlosloopgebieden en -uitlaatstroken dorpskernen Abbenbroek, Geervliet, Heenvliet, Simonshaven en Zuidland",
    ⟨2, 57, .geen⟩, [2], some 1, false⟩,
  ⟨5, "Aanwijzingsbesluit hondenlosloopgebieden en -uitlaatstroken dorpskernen Abbenbroek, Geervliet, Heenvliet, Simonshaven en Zuidland",
    ⟨2, 58, .geen⟩, [3], some 2, false⟩,
  ⟨6, "Aanwijzingsbesluit cameratoezicht openbare plaatsen Nissewaard 2020-2025",
    ⟨2, 77, .geen⟩, [1], none, true⟩,
  ⟨7, "Aanwijzingsbesluit collectieve festiviteiten Nissewaard 2020", ⟨4, 2, .geen⟩, [1], none, false⟩,
  ⟨8, "Aanwijzingsbesluit parkeerexcessen grote voertuigen Nissewaard 2016", ⟨5, 8, .geen⟩, [2], none, false⟩,
  ⟨9, "Aanwijzingsbesluit Standplaatsen Nissewaard", ⟨5, 18, .geen⟩, [2], none, false⟩
]

/-- APV 6:5 leden 2–9. Grondslagen voor het genoemde besluit of besluitartikel.
De actuele geldigheid van elk genoemd besluit is een zelfstandige toets. -/
def art6_5_toegerekendeGrondslagen (besluit : String) (besluitArtikel : Option Nat) :
    List Art6_5_Grondslag :=
  art6_5_grondslagen.filter fun g =>
    g.besluit == besluit && (g.besluitArtikel.isNone || g.besluitArtikel == besluitArtikel)

set_option maxRecDepth 100000

/-- Elke grondslag in 6:5 lid 2–9 wijst naar een geldend artikel met de genoemde leden. -/
theorem art6_5_grondslagen_bestaan :
    art6_5_grondslagen.all (fun g => geldend g.art && g.leden.all (heeftLid g.art)) = true := by
  decide

/-- De leden 2–9 komen elk precies één keer voor. -/
theorem art6_5_leden : art6_5_grondslagen.map (·.lid) = [2, 3, 4, 5, 6, 7, 8, 9] := by decide

/-- **Inhoudelijk twijfelachtig** (bevinding 10): het Aanwijzingsbesluit Standplaatsen berust
volgens 6:5 lid 9 op 5:18 lid 2, maar dat lid gaat over het aanvraagformulier. De
bevoegdheid tot nadere regels staat in 5:18 lid 5. Dat lid bestaat. -/
example : heeftLid ⟨5, 18, .geen⟩ 5 = true := by decide

/-! ## APV 6:7 Citeertitel -/

/-- APV 6:7: de citeertitel. -/
def art6_7_citeertitel : String := "Algemene plaatselijke verordening Nissewaard 2020"

/-- De citeertitel van een verordening. Voor de oude APV staat alleen de naam in 6:4. -/
def art6_7_naam : Verordening → String
  | .apvNissewaard2020 => art6_7_citeertitel
  | .apvNissewaardOud => "Algemene plaatselijke verordening Nissewaard"

/-- De ingetrokken verordening heeft een andere naam dan deze: 6:4 trekt niet zichzelf in. -/
theorem art6_7_andere_naam : art6_7_naam .apvNissewaardOud ≠ art6_7_naam .apvNissewaard2020 := by
  decide

/-- De naam die 6:4 gebruikt is een **beginstuk** van de nieuwe citeertitel. Daarom is "de
Algemene plaatselijke verordening Nissewaard" in 6:4 niet scherp (bevinding 9). -/
theorem art6_7_oude_naam_is_prefix :
    art6_7_citeertitel = art6_7_naam .apvNissewaardOud ++ " 2020" := by decide

end Apv.H6
