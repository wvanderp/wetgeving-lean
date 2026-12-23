import Basis.Verwijzing
import Basis.Looptijd

/-!
# APV Nissewaard, bijlage 1: de kaarten van de bebouwde kommen

APV 1:1 verstaat onder bebouwde kom "de bebouwde kommen weergegeven op de kaart in bijlage 1
bij deze verordening". De toelichting op 1:1 noemt zes externe bijlagen bij het Gemeenteblad
(exb-2016-6119, 6120, 6121, 6123, 6124 en 6125). De kaarten zijn themakaarten "Bouwverordening
(WABO), Situatie komgrens" van 26 oktober 2015, tekeningnummers 99-60-2033-A en 99-60-2033-B.

Op elke kaart staat met een dikke lijn een gesloten komgrens. Waar een concrete plaats ligt, is
een feit dat van de kaart wordt afgelezen (`Ligging`); welke kom op welke kaart staat, staat hier.
-/

namespace Wetgeving.APVNissewaard2020.Bijlage1

/-- De kernen van de gemeente Nissewaard. -/
inductive Kern where
  | spijkenisse | hekelingen | abbenbroek | geervliet | heenvliet | oudenhoorn | simonshaven
  | zuidland
  deriving DecidableEq, Repr

/-- De acht kernen. -/
def Kern.alle : List Kern :=
  [.spijkenisse, .hekelingen, .abbenbroek, .geervliet, .heenvliet, .oudenhoorn, .simonshaven,
    .zuidland]

theorem Kern.mem_alle (k : Kern) : k ∈ Kern.alle := by cases k <;> decide

/-- Een gebied binnen een dikke komgrens op een van de kaarten. -/
inductive Kom where
  | kern (k : Kern)
  /-- Het afzonderlijk omlijnde terrein "Beerenplaat", ten oosten van Spijkenisse. -/
  | beerenplaat
  deriving DecidableEq, Repr

/-- Een kaartblad van bijlage 1. -/
structure Kaart where
  /-- Volgnummer van de externe bijlage: `exb-2016-<nummer>`. -/
  exb2016 : Nat
  tekening : String
  kommen : List Kom
  deriving DecidableEq, Repr

/-- De zeven kaarten die als externe bijlage zijn bekendgemaakt. -/
def bijlage1_kaarten : List Kaart :=
  [⟨6119, "99-60-2033-A", [.kern .abbenbroek]⟩,
   ⟨6120, "99-60-2033-A", [.kern .geervliet]⟩,
   ⟨6121, "99-60-2033-A", [.kern .heenvliet]⟩,
   ⟨6122, "99-60-2033-A", [.kern .oudenhoorn]⟩,
   ⟨6123, "99-60-2033-A", [.kern .simonshaven]⟩,
   ⟨6124, "99-60-2033-A", [.kern .zuidland]⟩,
   ⟨6125, "99-60-2033-B", [.kern .spijkenisse, .kern .hekelingen, .beerenplaat]⟩]

/-- De kaartnummers die de toelichting op APV 1:1 noemt. -/
def toelichting1_1_genoemd : List Nat := [6119, 6120, 6121, 6123, 6124, 6125]

/-- De kaarten die de toelichting noemt. -/
def kaartenVolgensToelichting : List Kaart :=
  bijlage1_kaarten.filter (fun k => toelichting1_1_genoemd.contains k.exb2016)

/-- De ligging van een plaats, van de kaarten afgelezen: binnen welke komgrens, als dat zo is. -/
structure Ligging where
  binnenKomgrens : Option Kom := none
  deriving DecidableEq, Repr

/-- Ligt de plaats binnen een kom die op een van de kaarten `ks` staat? -/
def binnenKaart (ks : List Kaart) (l : Ligging) : Bool :=
  match l.binnenKomgrens with
  | none => false
  | some k => ks.any (fun kaart => kaart.kommen.contains k)

/-- APV 1:1, "bebouwde kom": de plaats ligt binnen een komgrens op de kaart in bijlage 1.
Interpretatiekeuze: alle zeven bekendgemaakte kaarten horen bij bijlage 1, ook de kaart van
Oudenhoorn die de toelichting niet noemt. -/
@[artikel "1:1"]
def art1_1_binnenBebouwdeKom (l : Ligging) : Bool := binnenKaart bijlage1_kaarten l

/-- Elke kern heeft een bebouwde kom op een van de zeven kaarten. -/
theorem art1_1_elkeKern (k : Kern) : art1_1_binnenBebouwdeKom ⟨some (.kern k)⟩ = true := by
  cases k <;> decide

/-- **Bevinding.** De toelichting op APV 1:1 slaat exb-2016-6122 over. Volg je alleen de
genoemde kaarten, dan heeft Oudenhoorn als enige kern geen bebouwde kom en gelden de
APV-artikelen die "binnen de bebouwde kom" zeggen daar niet. -/
theorem toelichting1_1_alleenOudenhoornOntbreekt (k : Kern) :
    binnenKaart kaartenVolgensToelichting ⟨some (.kern k)⟩ = false ↔ k = .oudenhoorn := by
  cases k <;> decide

/-- Het terrein Beerenplaat hoort bij de bebouwde kom van bijlage 1, hoewel het geen kern is. -/
example : art1_1_binnenBebouwdeKom ⟨some .beerenplaat⟩ = true := by decide

/-- Buiten elke komgrens is er geen bebouwde kom. -/
example : art1_1_binnenBebouwdeKom {} = false := by decide

end Wetgeving.APVNissewaard2020.Bijlage1
