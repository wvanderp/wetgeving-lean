import Wetgeving.Rijk.Veteranenwet.H01.Begrippen
import Wetgeving.Rijk.WetNationaleOmbudsman.H02a.Kinderombudsman

/-!
# Wet Nationale ombudsman, hoofdstuk IIb: de Veteranenombudsman (art. 11f–11i)

Bron: BWBR0003372, toestand 2022-07-01.
<https://wetten.overheid.nl/BWBR0003372/2022-07-01>
-/

namespace Wetgeving.WetNationaleOmbudsman

open Veteranenwet (Hoedanigheid Inzet Band)

/-! ## Wie klaagt? (art. 11f en 11h) -/

/-- Wie bij de Veteranenombudsman aanklopt (art. 11h lid 1). -/
@[artikel "11f", artikel "11h" 1]
inductive Klager where
  /-- Iemand die zelf diende. -/
  | gediend (h : Hoedanigheid) (i : Inzet)
  /-- Iemand met een band met een veteraan. `namensVeteraan`: hij klaagt namens de veteraan, over diens behandeling. -/
  | verwant (b : Band) (namensVeteraan : Bool)
  deriving DecidableEq, Repr

/-- Art. 11h lid 1 met art. 11f: wie kan klagen: "Een veteraan of namens deze, een relatie van een veteraan". -/
@[artikel "11f", artikel "11h" 1]
def Klager.magKlagen : Klager → Bool
  | .gediend h i => Veteranenwet.veteraan h i
  | .verwant b namens => b.isRelatie && namens

/-- **De weduwe van een veteraan kan over haar eigen behandeling niet klagen.** Een relatie klaagt alleen "namens" de veteraan, terwijl art. 11g lid 1 onder c ook over klachten van relaties zelf gaat. -/
theorem relatie_alleenNamens (b : Band) : (Klager.verwant b false).magKlagen = false ∧ (Klager.verwant b true).magKlagen = b.isRelatie ∧ (Klager.verwant (.verwant 3) true).magKlagen = false ∧
    (Klager.gediend .krijgsmacht .geen).magKlagen = false ∧ (Klager.gediend .krijgsmacht (.missie true)).magKlagen = true := by
  refine ⟨by simp [Klager.magKlagen], by simp [Klager.magKlagen], by decide, by decide, by decide⟩

/-! ## Over wie? (art. 11h lid 1 en 3) -/

/-- Over wie de klacht gaat (art. 11h lid 1). -/
@[artikel "11h" 1, artikel "11h" 3]
inductive BeklaagdeVeteraan where
  /-- a -/
  | bestuursorgaan (g : Gedraging)
  /-- b: een orgaan van een rechtspersoon met een taak voor veteranen of een medewerker ervan.
  Bij een medewerker geeft het laatste argument aan of hij in zijn functie handelde (lid 3). -/
  | rechtspersoon (taak : Bool) (inFunctieAlsMedewerker : Bool := true)
  deriving DecidableEq, Repr

/-- Art. 11h lid 1: kan over deze instantie worden geklaagd? -/
@[artikel "11h" 1]
def BeklaagdeVeteraan.klachtMogelijk : BeklaagdeVeteraan → Bool
  | .bestuursorgaan g => g.onderDeWet
  | .rechtspersoon taak inFunctie => taak && inFunctie

/-- **In een gemeente met een eigen ombudsman kan een kind wel naar de Kinderombudsman, maar een veteraan niet naar de Veteranenombudsman.** Art. 11c lid 1 onder a maakt een uitzondering op art. 1a, art. 11h niet. -/
theorem veteraan_nietEigenVoorziening (d : Decentraal) : let g : Gedraging := { orgaan := .decentraal d, instantie := .decentraal }
    (BeklaagdeVeteraan.bestuursorgaan g).klachtMogelijk = false ∧ (BeklaagdeJeugd.bestuursorgaan g).klachtMogelijk = true := by
  simp [BeklaagdeVeteraan.klachtMogelijk, BeklaagdeJeugd.klachtMogelijk, Gedraging.onderDeWet, Gedraging.onderdelen, Orgaan.isDecentraal]

/-- **De Veteranenombudsman gaat over elke organisatie met een taak voor veteranen, de Kinderombudsman alleen over vier terreinen.** Een sportvereniging voor veteranen valt eronder, een gewone jeugdsportclub niet. -/
theorem veteraan_elkTerrein : (BeklaagdeVeteraan.rechtspersoon true).klachtMogelijk = true ∧ (BeklaagdeVeteraan.rechtspersoon false).klachtMogelijk = false ∧
    (BeklaagdeJeugd.rechtspersoon false .ander).klachtMogelijk = false := by decide

/-! ## Gedraging van een medewerker (art. 11h lid 3) -/

/-- Bij een veteraneninstelling kan een klacht over een medewerker in functie worden behandeld.
Privégedrag wordt op deze grond niet aan de instelling toegerekend. -/
theorem art11h_lid3_medewerker :
    (BeklaagdeVeteraan.rechtspersoon true true).klachtMogelijk = true ∧
    (BeklaagdeVeteraan.rechtspersoon true false).klachtMogelijk = false := by decide

/-! ## Bevoegdheden (art. 11g) -/

/-- Wat de Veteranenombudsman kan (art. 11g). -/
@[artikel "11g" 1]
inductive Veteranentaak where
  /-- a: onderzoek naar een instantie, naar aanleiding van een klacht of uit eigen beweging. -/
  | onderzoek (over : BeklaagdeVeteraan) (naKlacht : Bool) (feiten : Awb.Onbevoegdheidsfeiten)
  /-- b: advies aan regering of Kamers over de Veteranenwet en veteranenbeleid. -/
  | advies (gevraagd : Bool)
  /-- c: volgen hoe andere instanties klachten behandelen. `ombudsman`: die instantie is zelf de ombudsman. -/
  | monitoring (ombudsman : Bool)
  deriving DecidableEq, Repr

/-- Art. 11g lid 1: is hij bevoegd? Voor onderzoek mag art. 9:22 Awb niet in de weg staan. -/
@[artikel "11g" 1]
def Veteranentaak.bevoegd : Veteranentaak → Bool
  | .onderzoek over _ feiten => over.klachtMogelijk && feiten.bevoegd
  | .advies _ => true
  | .monitoring ombudsman => !ombudsman

/-- **Loopt er een zaak bij de rechter, dan kan de Veteranenombudsman niets onderzoeken, ook niet uit eigen beweging.** Advies geven kan altijd. -/
theorem veteranen_nietNaastRechter (o : BeklaagdeVeteraan) (k v : Bool) : (Veteranentaak.onderzoek o k { beklagOfBeroepLoopt := true }).bevoegd = false ∧
    (Veteranentaak.onderzoek o k {}).bevoegd = o.klachtMogelijk ∧ (Veteranentaak.advies v).bevoegd = true ∧ (Veteranentaak.monitoring v).bevoegd = !v := by
  have h1 : ({ beklagOfBeroepLoopt := true } : Awb.Onbevoegdheidsfeiten).bevoegd = false := by decide
  have h2 : ({} : Awb.Onbevoegdheidsfeiten).bevoegd = true := by decide
  simp [Veteranentaak.bevoegd, h1, h2]

/-! ## Onderzoeksplicht (art. 11h lid 2 en 11i) -/

/-- Art. 11h lid 2 en 11i lid 1, met titel 9.2 Awb: wat moet de Veteranenombudsman met een klacht? Er is geen uitzondering voor organisaties en geen mondelinge klacht. -/
@[artikel "11h" 2, artikel "11i" 1]
def onderzoeksplichtVeteraan (klager : Klager) (over : BeklaagdeVeteraan) (f : Awb.Onbevoegdheidsfeiten) (g : List Awb.GeenPlicht) (t : Awb.Verzoektermijn) (ingediend : Dag) : Awb.Onderzoeksplicht :=
  if !(klager.magKlagen && over.klachtMogelijk) then .onbevoegd else Awb.onderzoeksplicht f g t ingediend

/-- **Een klacht over een veteraneninstelling móét worden onderzocht, een klacht over een jeugdhulpinstelling niet.** Art. 11d lid 3 geeft alleen de Kinderombudsman de vrije keus. -/
theorem veteranen_welVerplicht (klager : Klager) (h : klager.magKlagen = true) (t : Awb.Verzoektermijn) (d : Dag) (ht : t.teLaat d = false) :
    onderzoeksplichtVeteraan klager (.rechtspersoon true) {} [] t d = .verplicht ∧
      Kinderklacht.onderzoeksplicht { over := .rechtspersoon true .jeugdhulp, termijn := t, ingediend := d } = .vrij := by
  have hb : ({} : Awb.Onbevoegdheidsfeiten).bevoegd = true := by decide
  constructor
  · simp [onderzoeksplichtVeteraan, h, BeklaagdeVeteraan.klachtMogelijk, Awb.onderzoeksplicht, hb, ht]
  · simp [Kinderklacht.onderzoeksplicht, Kinderklacht.geldendeGronden, BeklaagdeJeugd.klachtMogelijk, Awb.onderzoeksplicht, hb, ht]

end Wetgeving.WetNationaleOmbudsman
