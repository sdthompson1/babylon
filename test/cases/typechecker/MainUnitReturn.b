module MainUnitReturn
interface {
    // A declared return type is not allowed, not even {}.
    function main(): {}
    {
        return {};
    }
}
